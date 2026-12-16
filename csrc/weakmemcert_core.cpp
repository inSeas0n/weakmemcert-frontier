/*
 * WeakMemCert v1.0.0 — Zero-Dependency C++20 / AVX-512F Core Engine (weakmemcert_core.cpp)
 *
 * Build on Windows (VS 2022 BuildTools):
 *   cmd /c '"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul &&
 *     cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /LD /W3 csrc\weakmemcert_core.cpp /Fe:artifacts\build\weakmemcert_core.dll'
 *
 * Bit-for-bit mirrors Lean 4.37.0 WeakMemCert/KATMemoryCore.lean & DRedCycleSoundness.lean.
 */

#define WEAKMEMCERT_BUILD_DLL
#include "weakmemcert_core.h"

#include <chrono>
#include <cstring>

#if defined(_MSC_VER)
#  pragma fp_contract(off)
#  include <intrin.h>
#  include <immintrin.h>
#elif defined(__GNUC__) || defined(__clang__)
#  pragma STDC FP_CONTRACT OFF
#  include <immintrin.h>
#  include <cpuid.h>
#endif

namespace {

static inline bool is_valid_n(int32_t n) noexcept {
    return n >= 0 && n <= WMC_MAX_EVENTS;
}

static inline uint64_t valid_row_mask(int32_t n) noexcept {
    if (n <= 0) return 0ULL;
    if (n >= 64) return ~0ULL;
    return (1ULL << static_cast<uint32_t>(n)) - 1ULL;
}

static inline bool is_mem_op(uint32_t k) noexcept {
    return k == WMC_OP_READ || k == WMC_OP_WRITE || k == WMC_OP_RMW;
}

static inline bool is_read_like(uint32_t k) noexcept {
    return k == WMC_OP_READ || k == WMC_OP_RMW;
}

static inline bool is_write_like(uint32_t k) noexcept {
    return k == WMC_OP_WRITE || k == WMC_OP_RMW;
}

static inline bool is_release_ord(uint32_t o) noexcept {
    return o == WMC_ORD_RELEASE || o == WMC_ORD_ACQ_REL || o == WMC_ORD_SEQ_CST;
}

static inline bool is_acquire_ord(uint32_t o) noexcept {
    return o == WMC_ORD_ACQUIRE || o == WMC_ORD_ACQ_REL || o == WMC_ORD_SEQ_CST;
}

static inline bool is_seq_cst_ord(uint32_t o) noexcept {
    return o == WMC_ORD_SEQ_CST;
}

static inline bool is_non_atomic_ord(uint32_t o) noexcept {
    return o == WMC_ORD_NON_ATOMIC;
}

static inline bool is_full_fence(uint32_t fk) noexcept {
    return fk == WMC_FENCE_MFENCE || fk == WMC_FENCE_DMB_ISH || fk == WMC_FENCE_SC;
}

static inline bool is_store_fence(uint32_t fk) noexcept {
    return fk == WMC_FENCE_MFENCE || fk == WMC_FENCE_SFENCE ||
           fk == WMC_FENCE_DMB_ISH || fk == WMC_FENCE_DMB_ST || fk == WMC_FENCE_SC;
}

static inline bool is_load_fence(uint32_t fk) noexcept {
    return fk == WMC_FENCE_MFENCE || fk == WMC_FENCE_LFENCE ||
           fk == WMC_FENCE_DMB_ISH || fk == WMC_FENCE_DMB_LD || fk == WMC_FENCE_SC;
}

static inline bool is_sc_fence(uint32_t fk) noexcept {
    return fk == WMC_FENCE_MFENCE || fk == WMC_FENCE_SC;
}

static inline bool is_sc_event(const WmcEvent& e) noexcept {
    return is_seq_cst_ord(e.order) || (e.kind == WMC_OP_FENCE && is_sc_fence(e.fence_kind));
}

static inline bool is_fsc_event(const WmcEvent& e) noexcept {
    return e.kind == WMC_OP_FENCE && is_sc_fence(e.fence_kind);
}

static inline bool is_ocaml_atomic(const WmcEvent& e) noexcept {
    return e.tid != 0 && is_mem_op(e.kind) && !is_non_atomic_ord(e.order);
}

static inline bool is_prefix_closed_model(int32_t model_id) noexcept {
    return model_id >= WMC_MODEL_TSO && model_id <= WMC_MODEL_OCAML;
}

static inline void zero_mat(uint64_t* m) noexcept {
    std::memset(m, 0, sizeof(uint64_t) * WMC_MAX_EVENTS);
}

/* Pure AVX-512F masked OR: dst[i] = a[i] | b[i] for i in 0..n-1 */
static inline void mat_or(const uint64_t* a, const uint64_t* b, int32_t n, uint64_t* dst) noexcept {
#if defined(__AVX512F__)
    int32_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512i va = _mm512_loadu_si512(a + i);
        __m512i vb = _mm512_loadu_si512(b + i);
        _mm512_storeu_si512(dst + i, _mm512_or_si512(va, vb));
    }
    if (i < n) {
        __mmask8 tail = static_cast<__mmask8>((1U << static_cast<uint32_t>(n - i)) - 1U);
        __m512i va = _mm512_maskz_loadu_epi64(tail, a + i);
        __m512i vb = _mm512_maskz_loadu_epi64(tail, b + i);
        _mm512_mask_storeu_epi64(dst + i, tail, _mm512_or_si512(va, vb));
    }
#else
    for (int32_t i = 0; i < n; ++i) {
        dst[i] = a[i] | b[i];
    }
#endif
}

/* Pure AVX-512F masked diff: dst[i] = a[i] & ~b[i] for i in 0..n-1 */
static inline void mat_diff(const uint64_t* a, const uint64_t* b, int32_t n, uint64_t* dst) noexcept {
#if defined(__AVX512F__)
    int32_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512i va = _mm512_loadu_si512(a + i);
        __m512i vb = _mm512_loadu_si512(b + i);
        _mm512_storeu_si512(dst + i, _mm512_andnot_si512(vb, va));
    }
    if (i < n) {
        __mmask8 tail = static_cast<__mmask8>((1U << static_cast<uint32_t>(n - i)) - 1U);
        __m512i va = _mm512_maskz_loadu_epi64(tail, a + i);
        __m512i vb = _mm512_maskz_loadu_epi64(tail, b + i);
        _mm512_mask_storeu_epi64(dst + i, tail, _mm512_andnot_si512(vb, va));
    }
#else
    for (int32_t i = 0; i < n; ++i) {
        dst[i] = a[i] & ~b[i];
    }
#endif
}

/* Boolean matrix multiplication A ; B on n x n bitset matrices. */
static inline void mat_mul(const uint64_t* a, const uint64_t* b, int32_t n, uint64_t* dst) noexcept {
    uint64_t mask = valid_row_mask(n);
    for (int32_t i = 0; i < n; ++i) {
        uint64_t row = a[i] & mask;
        uint64_t acc = 0ULL;
        while (row != 0ULL) {
#if defined(_MSC_VER)
            unsigned long idx = 0;
            _BitScanForward64(&idx, row);
            int32_t j = static_cast<int32_t>(idx);
#else
            int32_t j = __builtin_ctzll(row);
#endif
            acc |= b[j];
            row &= (row - 1ULL);
        }
        dst[i] = acc & mask;
    }
    for (int32_t i = n; i < WMC_MAX_EVENTS; ++i) {
        dst[i] = 0ULL;
    }
}

/* Check if any diagonal entry m[i][i] is set. */
static inline bool has_diag(const uint64_t* m, int32_t n) noexcept {
    for (int32_t i = 0; i < n; ++i) {
        if ((m[i] >> static_cast<uint32_t>(i)) & 1ULL) {
            return true;
        }
    }
    return false;
}

/* Check if irreflexive(A ; B) is violated: exists i, j with A[i][j] && B[j][i]. */
static inline bool has_compose_loop(const uint64_t* a, const uint64_t* b, int32_t n) noexcept {
    uint64_t mask = valid_row_mask(n);
    for (int32_t i = 0; i < n; ++i) {
        uint64_t row = a[i] & mask;
        while (row != 0ULL) {
#if defined(_MSC_VER)
            unsigned long idx = 0;
            _BitScanForward64(&idx, row);
            int32_t j = static_cast<int32_t>(idx);
#else
            int32_t j = __builtin_ctzll(row);
#endif
            if ((b[j] >> static_cast<uint32_t>(i)) & 1ULL) {
                return true;
            }
            row &= (row - 1ULL);
        }
    }
    return false;
}

/* Derive fr = (rf^-1 ; co) \ id. */
static inline void derive_fr(const uint64_t* rf, const uint64_t* co, int32_t n, uint64_t* fr_out) noexcept {
    zero_mat(fr_out);
    uint64_t mask = valid_row_mask(n);
    for (int32_t w1 = 0; w1 < n; ++w1) {
        uint64_t co_w1 = co[w1] & mask;
        if (co_w1 == 0ULL) continue;
        uint64_t readers = rf[w1] & mask;
        while (readers != 0ULL) {
#if defined(_MSC_VER)
            unsigned long idx = 0;
            _BitScanForward64(&idx, readers);
            int32_t r = static_cast<int32_t>(idx);
#else
            int32_t r = __builtin_ctzll(readers);
#endif
            fr_out[r] |= (co_w1 & ~(1ULL << static_cast<uint32_t>(r)));
            readers &= (readers - 1ULL);
        }
    }
}

/* Check whether an intermediate fence matching mask `fence_mask` sits between u and v in po_tc. */
static inline bool has_fence_between(
    const uint64_t* po_tc,
    int32_t u,
    int32_t v,
    uint64_t fence_mask,
    int32_t n
) noexcept {
    uint64_t cands = po_tc[u] & fence_mask;
    uint64_t vbit = 1ULL << static_cast<uint32_t>(v);
    while (cands != 0ULL) {
#if defined(_MSC_VER)
        unsigned long idx = 0;
        _BitScanForward64(&idx, cands);
        int32_t f = static_cast<int32_t>(idx);
#else
        int32_t f = __builtin_ctzll(cands);
#endif
        if (f < n && (po_tc[f] & vbit) != 0ULL) {
            return true;
        }
        cands &= (cands - 1ULL);
    }
    return false;
}

/* FIPS 180-4 SHA-256 implementation (zero external dependencies). */
static constexpr uint32_t kSha256[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) noexcept {
    return (x >> n) | (x << (32u - n));
}

struct Sha256Ctx {
    uint32_t state[8];
    uint64_t total_len;
    uint8_t buf[64];
    size_t buf_len;

    void init() noexcept {
        state[0] = 0x6a09e667u;
        state[1] = 0xbb67ae85u;
        state[2] = 0x3c6ef372u;
        state[3] = 0xa54ff53au;
        state[4] = 0x510e527fu;
        state[5] = 0x9b05688cu;
        state[6] = 0x1f83d9abu;
        state[7] = 0x5be0cd19u;
        total_len = 0;
        buf_len = 0;
    }

    void transform(const uint8_t block[64]) noexcept {
        uint32_t w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = (static_cast<uint32_t>(block[i * 4]) << 24) |
                   (static_cast<uint32_t>(block[i * 4 + 1]) << 16) |
                   (static_cast<uint32_t>(block[i * 4 + 2]) << 8) |
                   static_cast<uint32_t>(block[i * 4 + 3]);
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
        uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = h + s1 + ch + kSha256[i] + w[i];
            uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = s0 + maj;
            h = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        state[0] += a; state[1] += b; state[2] += c; state[3] += d;
        state[4] += e; state[5] += f; state[6] += g; state[7] += h;
    }

    void update(const uint8_t* data, uint64_t len) noexcept {
        total_len += len;
        uint64_t off = 0;
        if (buf_len > 0) {
            size_t need = 64 - buf_len;
            if (len < need) {
                std::memcpy(buf + buf_len, data, static_cast<size_t>(len));
                buf_len += static_cast<size_t>(len);
                return;
            }
            std::memcpy(buf + buf_len, data, need);
            transform(buf);
            buf_len = 0;
            off += need;
        }
        while (off + 64 <= len) {
            transform(data + off);
            off += 64;
        }
        if (off < len) {
            buf_len = static_cast<size_t>(len - off);
            std::memcpy(buf, data + off, buf_len);
        }
    }

    void finish(uint8_t out[32]) noexcept {
        uint64_t bit_len = total_len * 8ULL;
        buf[buf_len++] = 0x80u;
        if (buf_len > 56) {
            std::memset(buf + buf_len, 0, 64 - buf_len);
            transform(buf);
            buf_len = 0;
        }
        std::memset(buf + buf_len, 0, 56 - buf_len);
        for (int i = 0; i < 8; ++i) {
            buf[56 + i] = static_cast<uint8_t>((bit_len >> ((7 - i) * 8)) & 0xFFu);
        }
        transform(buf);
        for (int i = 0; i < 8; ++i) {
            out[i * 4 + 0] = static_cast<uint8_t>((state[i] >> 24) & 0xFFu);
            out[i * 4 + 1] = static_cast<uint8_t>((state[i] >> 16) & 0xFFu);
            out[i * 4 + 2] = static_cast<uint8_t>((state[i] >> 8) & 0xFFu);
            out[i * 4 + 3] = static_cast<uint8_t>(state[i] & 0xFFu);
        }
    }
};

static inline void put_le32(Sha256Ctx& ctx, uint32_t v) noexcept {
    uint8_t b[4] = {
        static_cast<uint8_t>(v & 0xFFu),
        static_cast<uint8_t>((v >> 8) & 0xFFu),
        static_cast<uint8_t>((v >> 16) & 0xFFu),
        static_cast<uint8_t>((v >> 24) & 0xFFu)
    };
    ctx.update(b, 4);
}

static inline void put_le64(Sha256Ctx& ctx, uint64_t v) noexcept {
    uint8_t b[8];
    for (int i = 0; i < 8; ++i) {
        b[i] = static_cast<uint8_t>((v >> (i * 8)) & 0xFFu);
    }
    ctx.update(b, 8);
}

}  // namespace

extern "C" {

WMC_API uint32_t wmc_cpu_features(void) {
    uint32_t flags = 0;
#if defined(__AVX512F__)
    flags |= 1u;
#endif
#if defined(_MSC_VER)
    int info[4] = {0, 0, 0, 0};
    __cpuidex(info, 7, 0);
    if ((info[1] & (1 << 16)) != 0) {
        flags |= 2u;  /* AVX-512F bit in EBX */
    }
#elif defined(__GNUC__) || defined(__clang__)
    unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
    if (__get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx)) {
        if ((ebx & (1u << 16)) != 0u) {
            flags |= 2u;
        }
    }
#endif
    return flags;
}

WMC_API int32_t wmc_tc_bitset64(const uint64_t* adj_in, int32_t n, uint64_t* tc_out) {
    if (!adj_in || !tc_out || !is_valid_n(n)) return -1;
    uint64_t mask = valid_row_mask(n);
    alignas(64) uint64_t rows[WMC_MAX_EVENTS];
    for (int32_t i = 0; i < n; ++i) {
        rows[i] = adj_in[i] & mask;
    }
    for (int32_t i = n; i < WMC_MAX_EVENTS; ++i) {
        rows[i] = 0ULL;
    }

#if defined(__AVX512F__)
    for (int32_t k = 0; k < n; ++k) {
        uint64_t rk = rows[k];
        if (rk == 0ULL) continue;
        __m512i v_rk = _mm512_set1_epi64(static_cast<long long>(rk));
        __m512i v_bitk = _mm512_set1_epi64(static_cast<long long>(1ULL << static_cast<uint32_t>(k)));
        int32_t i = 0;
        for (; i + 8 <= n; i += 8) {
            __m512i vr = _mm512_load_si512(rows + i);
            __mmask8 m = _mm512_test_epi64_mask(vr, v_bitk);
            if (m != 0) {
                __m512i vnew = _mm512_mask_or_epi64(vr, m, vr, v_rk);
                _mm512_store_si512(rows + i, vnew);
            }
        }
        if (i < n) {
            __mmask8 tail = static_cast<__mmask8>((1U << static_cast<uint32_t>(n - i)) - 1U);
            __m512i vr = _mm512_maskz_loadu_epi64(tail, rows + i);
            __mmask8 m = _mm512_mask_test_epi64_mask(tail, vr, v_bitk);
            if (m != 0) {
                __m512i vnew = _mm512_mask_or_epi64(vr, m, vr, v_rk);
                _mm512_mask_storeu_epi64(rows + i, tail, vnew);
            }
        }
    }
#else
    for (int32_t k = 0; k < n; ++k) {
        uint64_t rk = rows[k];
        if (rk == 0ULL) continue;
        uint64_t bitk = 1ULL << static_cast<uint32_t>(k);
        for (int32_t i = 0; i < n; ++i) {
            if (rows[i] & bitk) {
                rows[i] |= rk;
            }
        }
    }
#endif

    for (int32_t i = 0; i < n; ++i) {
        tc_out[i] = rows[i];
    }
    for (int32_t i = n; i < WMC_MAX_EVENTS; ++i) {
        tc_out[i] = 0ULL;
    }
    return 0;
}

WMC_API int32_t wmc_has_cycle_bitset64(const uint64_t* adj_in, int32_t n) {
    if (!adj_in || !is_valid_n(n)) return -1;
    alignas(64) uint64_t tc[WMC_MAX_EVENTS];
    if (wmc_tc_bitset64(adj_in, n, tc) != 0) return -1;
    return has_diag(tc, n) ? 1 : 0;
}

WMC_API int32_t wmc_dred_retract_bitset64(
    const uint64_t* base_adj,
    const uint64_t* tc_old,
    const uint64_t* del_adj,
    int32_t n,
    uint64_t* tc_out
) {
    if (!base_adj || !tc_old || !del_adj || !tc_out || !is_valid_n(n)) return -1;
    uint64_t mask = valid_row_mask(n);
    alignas(64) uint64_t affected[WMC_MAX_EVENTS];
    alignas(64) uint64_t unaffected[WMC_MAX_EVENTS];
    alignas(64) uint64_t surviving[WMC_MAX_EVENTS];
    alignas(64) uint64_t seed[WMC_MAX_EVENTS];
    zero_mat(affected);

    bool any_del = false;
    for (int32_t x = 0; x < n; ++x) {
        uint64_t del_x = del_adj[x] & mask;
        if (del_x == 0ULL) continue;
        any_del = true;
        uint64_t reach_from_del = 0ULL;
        uint64_t drow = del_x;
        while (drow != 0ULL) {
#if defined(_MSC_VER)
            unsigned long idx = 0;
            _BitScanForward64(&idx, drow);
            int32_t y = static_cast<int32_t>(idx);
#else
            int32_t y = __builtin_ctzll(drow);
#endif
            reach_from_del |= (1ULL << static_cast<uint32_t>(y)) | (tc_old[y] & mask);
            drow &= (drow - 1ULL);
        }
        uint64_t xbit = 1ULL << static_cast<uint32_t>(x);
        for (int32_t u = 0; u < n; ++u) {
            if (u == x || (tc_old[u] & xbit) != 0ULL) {
                affected[u] |= reach_from_del;
            }
        }
    }

    if (!any_del) {
        for (int32_t i = 0; i < n; ++i) tc_out[i] = tc_old[i] & mask;
        for (int32_t i = n; i < WMC_MAX_EVENTS; ++i) tc_out[i] = 0ULL;
        return 0;
    }

    /* Phase 1: Over-delete affected derived pairs; keep unaffected + surviving base edges */
    mat_diff(tc_old, affected, n, unaffected);
    mat_diff(base_adj, del_adj, n, surviving);
    mat_or(unaffected, surviving, n, seed);

    /* Phase 2: Re-derive surviving transitive closures using AVX-512F Warshall on seed */
    return wmc_tc_bitset64(seed, n, tc_out);
}

WMC_API int32_t wmc_eval_kat_graph(
    const WmcGraph* g,
    int32_t model_id,
    WmcEvalResult* out
) {
    if (!g || !out || !is_valid_n(g->num_events)) return -1;
    if (model_id < WMC_MODEL_TSO || model_id > WMC_MODEL_RLX_UNSAFE) return -2;

    const int32_t n = g->num_events;
    const uint64_t mask = valid_row_mask(n);

    alignas(64) uint64_t po_m[WMC_MAX_EVENTS];
    alignas(64) uint64_t rf_m[WMC_MAX_EVENTS];
    alignas(64) uint64_t co_m[WMC_MAX_EVENTS];
    alignas(64) uint64_t dep_m[WMC_MAX_EVENTS];
    for (int32_t i = 0; i < n; ++i) {
        po_m[i] = g->po[i] & mask;
        rf_m[i] = g->rf[i] & mask;
        co_m[i] = g->co[i] & mask;
        dep_m[i] = g->dep[i] & mask;
    }
    for (int32_t i = n; i < WMC_MAX_EVENTS; ++i) {
        po_m[i] = rf_m[i] = co_m[i] = dep_m[i] = 0ULL;
    }

    alignas(64) uint64_t po_tc[WMC_MAX_EVENTS];
    alignas(64) uint64_t fr_m[WMC_MAX_EVENTS];
    wmc_tc_bitset64(po_m, n, po_tc);
    derive_fr(rf_m, co_m, n, fr_m);

    /* SC consistency: acyclic(po U rf U co U fr) */
    alignas(64) uint64_t tmp1[WMC_MAX_EVENTS];
    alignas(64) uint64_t tmp2[WMC_MAX_EVENTS];
    alignas(64) uint64_t sc_m[WMC_MAX_EVENTS];
    mat_or(co_m, fr_m, n, tmp1);
    mat_or(rf_m, tmp1, n, tmp2);
    mat_or(po_m, tmp2, n, sc_m);
    const bool sc_cons = (wmc_has_cycle_bitset64(sc_m, n) == 0);

    /* Precompute fence bitmasks and common relations */
    uint64_t full_fence_mask = 0ULL;
    uint64_t store_fence_mask = 0ULL;
    uint64_t load_fence_mask = 0ULL;
    for (int32_t i = 0; i < n; ++i) {
        if (g->events[i].kind == WMC_OP_FENCE) {
            uint64_t b = 1ULL << static_cast<uint32_t>(i);
            if (is_full_fence(g->events[i].fence_kind)) full_fence_mask |= b;
            if (is_store_fence(g->events[i].fence_kind)) store_fence_mask |= b;
            if (is_load_fence(g->events[i].fence_kind)) load_fence_mask |= b;
        }
    }

    /* po_loc & uniproc & nta */
    alignas(64) uint64_t po_loc[WMC_MAX_EVENTS];
    alignas(64) uint64_t rfe_m[WMC_MAX_EVENTS];
    zero_mat(po_loc);
    zero_mat(rfe_m);
    for (int32_t u = 0; u < n; ++u) {
        const WmcEvent& eu = g->events[u];
        uint64_t prow = po_tc[u];
        if (is_mem_op(eu.kind) && prow != 0ULL) {
            for (int32_t v = 0; v < n; ++v) {
                if ((prow >> static_cast<uint32_t>(v)) & 1ULL) {
                    const WmcEvent& ev = g->events[v];
                    if (is_mem_op(ev.kind) && eu.loc == ev.loc) {
                        po_loc[u] |= (1ULL << static_cast<uint32_t>(v));
                    }
                }
            }
        }
        uint64_t rrow = rf_m[u];
        while (rrow != 0ULL) {
#if defined(_MSC_VER)
            unsigned long idx = 0;
            _BitScanForward64(&idx, rrow);
            int32_t v = static_cast<int32_t>(idx);
#else
            int32_t v = __builtin_ctzll(rrow);
#endif
            if (eu.tid != g->events[v].tid) {
                rfe_m[u] |= (1ULL << static_cast<uint32_t>(v));
            }
            rrow &= (rrow - 1ULL);
        }
    }

    alignas(64) uint64_t uniproc_m[WMC_MAX_EVENTS];
    mat_or(po_loc, tmp2, n, uniproc_m);
    const bool uniproc = (wmc_has_cycle_bitset64(uniproc_m, n) == 0);

    alignas(64) uint64_t po_rf[WMC_MAX_EVENTS];
    mat_or(po_m, rf_m, n, po_rf);
    const bool nta = (wmc_has_cycle_bitset64(po_rf, n) == 0);

    bool model_cons = false;
    bool has_data_race = false;

    if (model_id == WMC_MODEL_TSO || model_id == WMC_MODEL_PSO) {
        alignas(64) uint64_t ppo[WMC_MAX_EVENTS];
        zero_mat(ppo);
        for (int32_t u = 0; u < n; ++u) {
            const WmcEvent& eu = g->events[u];
            if (!is_mem_op(eu.kind)) continue;
            uint64_t prow = po_tc[u];
            while (prow != 0ULL) {
#if defined(_MSC_VER)
                unsigned long idx = 0;
                _BitScanForward64(&idx, prow);
                int32_t v = static_cast<int32_t>(idx);
#else
                int32_t v = __builtin_ctzll(prow);
#endif
                const WmcEvent& ev = g->events[v];
                if (is_mem_op(ev.kind)) {
                    bool keep = false;
                    if (model_id == WMC_MODEL_TSO) {
                        if (!(eu.kind == WMC_OP_WRITE && ev.kind == WMC_OP_READ)) {
                            keep = true;
                        } else {
                            keep = is_seq_cst_ord(eu.order) ||
                                   has_fence_between(po_tc, u, v, full_fence_mask, n);
                        }
                    } else { /* PSO */
                        if (eu.kind == WMC_OP_READ || eu.kind == WMC_OP_RMW) {
                            keep = true;
                        } else if (eu.kind == WMC_OP_WRITE) {
                            if (ev.kind == WMC_OP_RMW) {
                                keep = true;
                            } else if (ev.kind == WMC_OP_WRITE) {
                                keep = (eu.loc == ev.loc) ||
                                       is_release_ord(ev.order) ||
                                       is_seq_cst_ord(eu.order) ||
                                       has_fence_between(po_tc, u, v, store_fence_mask, n);
                            } else if (ev.kind == WMC_OP_READ) {
                                keep = is_seq_cst_ord(eu.order) ||
                                       has_fence_between(po_tc, u, v, full_fence_mask, n);
                            }
                        }
                    }
                    if (keep) ppo[u] |= (1ULL << static_cast<uint32_t>(v));
                }
                prow &= (prow - 1ULL);
            }
        }
        alignas(64) uint64_t ext_m[WMC_MAX_EVENTS];
        alignas(64) uint64_t comb[WMC_MAX_EVENTS];
        mat_or(rfe_m, tmp1, n, ext_m);
        mat_or(ppo, ext_m, n, comb);
        model_cons = uniproc && nta && (wmc_has_cycle_bitset64(comb, n) == 0);
    } else if (model_id == WMC_MODEL_RA || model_id == WMC_MODEL_RC11) {
        alignas(64) uint64_t sw_direct[WMC_MAX_EVENTS];
        alignas(64) uint64_t rel_f[WMC_MAX_EVENTS];
        alignas(64) uint64_t acq_f[WMC_MAX_EVENTS];
        alignas(64) uint64_t rf_to_acq[WMC_MAX_EVENTS];
        alignas(64) uint64_t rel_from_w[WMC_MAX_EVENTS];
        zero_mat(sw_direct);
        zero_mat(rel_f);
        zero_mat(acq_f);
        zero_mat(rf_to_acq);
        zero_mat(rel_from_w);

        for (int32_t u = 0; u < n; ++u) {
            const WmcEvent& eu = g->events[u];
            uint64_t rrow = rf_m[u];
            while (rrow != 0ULL) {
#if defined(_MSC_VER)
                unsigned long idx = 0;
                _BitScanForward64(&idx, rrow);
                int32_t v = static_cast<int32_t>(idx);
#else
                int32_t v = __builtin_ctzll(rrow);
#endif
                const WmcEvent& ev = g->events[v];
                uint64_t vbit = 1ULL << static_cast<uint32_t>(v);
                if (eu.tid != 0 && is_write_like(eu.kind) && is_read_like(ev.kind) &&
                    is_release_ord(eu.order) && is_acquire_ord(ev.order)) {
                    sw_direct[u] |= vbit;
                }
                if (is_acquire_ord(ev.order)) {
                    rf_to_acq[u] |= vbit;
                }
                if (eu.tid != 0 && is_release_ord(eu.order)) {
                    rel_from_w[u] |= vbit;
                }
                rrow &= (rrow - 1ULL);
            }
            uint64_t prow = po_tc[u];
            while (prow != 0ULL) {
#if defined(_MSC_VER)
                unsigned long idx = 0;
                _BitScanForward64(&idx, prow);
                int32_t v = static_cast<int32_t>(idx);
#else
                int32_t v = __builtin_ctzll(prow);
#endif
                const WmcEvent& ev = g->events[v];
                uint64_t vbit = 1ULL << static_cast<uint32_t>(v);
                if (eu.kind == WMC_OP_FENCE && is_store_fence(eu.fence_kind) && is_write_like(ev.kind)) {
                    rel_f[u] |= vbit;
                }
                if (is_read_like(eu.kind) && ev.kind == WMC_OP_FENCE && is_load_fence(ev.fence_kind)) {
                    acq_f[u] |= vbit;
                }
                prow &= (prow - 1ULL);
            }
        }
        alignas(64) uint64_t sw1[WMC_MAX_EVENTS];
        alignas(64) uint64_t sw2[WMC_MAX_EVENTS];
        alignas(64) uint64_t sw3a[WMC_MAX_EVENTS];
        alignas(64) uint64_t sw3[WMC_MAX_EVENTS];
        alignas(64) uint64_t sw[WMC_MAX_EVENTS];
        mat_mul(rel_f, rf_to_acq, n, sw1);
        mat_mul(rel_from_w, acq_f, n, sw2);
        mat_mul(rel_f, rf_m, n, sw3a);
        mat_mul(sw3a, acq_f, n, sw3);
        mat_or(sw_direct, sw1, n, sw);
        mat_or(sw, sw2, n, sw);
        mat_or(sw, sw3, n, sw);

        alignas(64) uint64_t po_sw[WMC_MAX_EVENTS];
        alignas(64) uint64_t hb[WMC_MAX_EVENTS];
        alignas(64) uint64_t eco[WMC_MAX_EVENTS];
        mat_or(po_m, sw, n, po_sw);
        wmc_tc_bitset64(po_sw, n, hb);
        wmc_tc_bitset64(tmp2, n, eco);

        bool ra_ok = nta && !has_diag(hb, n) && !has_compose_loop(hb, eco, n);
        if (model_id == WMC_MODEL_RA) {
            model_cons = ra_ok;
        } else {
            /* RC11 data-race check */
            for (int32_t i = 0; i < n && !has_data_race; ++i) {
                const WmcEvent& a = g->events[i];
                if (a.tid == 0 || !is_mem_op(a.kind)) continue;
                for (int32_t j = 0; j < n; ++j) {
                    if (i == j) continue;
                    const WmcEvent& b = g->events[j];
                    if (b.tid == 0 || a.tid == b.tid || !is_mem_op(b.kind) || a.loc != b.loc) continue;
                    if (!is_write_like(a.kind) && !is_write_like(b.kind)) continue;
                    if (!is_non_atomic_ord(a.order) && !is_non_atomic_ord(b.order)) continue;
                    bool ordered = (((hb[i] >> static_cast<uint32_t>(j)) & 1ULL) != 0ULL) ||
                                   (((hb[j] >> static_cast<uint32_t>(i)) & 1ULL) != 0ULL);
                    if (!ordered) {
                        has_data_race = true;
                        break;
                    }
                }
            }
            /* RC11 psc relation */
            alignas(64) uint64_t psc_direct[WMC_MAX_EVENTS];
            alignas(64) uint64_t fsc_hb[WMC_MAX_EVENTS];
            alignas(64) uint64_t hb_fsc[WMC_MAX_EVENTS];
            alignas(64) uint64_t sc_cofr[WMC_MAX_EVENTS];
            alignas(64) uint64_t cofr_sc[WMC_MAX_EVENTS];
            alignas(64) uint64_t fsc_eco[WMC_MAX_EVENTS];
            alignas(64) uint64_t eco_fsc[WMC_MAX_EVENTS];
            zero_mat(psc_direct);
            zero_mat(fsc_hb);
            zero_mat(hb_fsc);
            zero_mat(sc_cofr);
            zero_mat(cofr_sc);
            zero_mat(fsc_eco);
            zero_mat(eco_fsc);

            uint64_t sc_mask = 0ULL;
            uint64_t fsc_mask = 0ULL;
            for (int32_t i = 0; i < n; ++i) {
                uint64_t b = 1ULL << static_cast<uint32_t>(i);
                if (is_sc_event(g->events[i])) sc_mask |= b;
                if (is_fsc_event(g->events[i])) fsc_mask |= b;
            }
            for (int32_t i = 0; i < n; ++i) {
                uint64_t self_bit = 1ULL << static_cast<uint32_t>(i);
                bool i_sc = (sc_mask & self_bit) != 0ULL;
                bool i_fsc = (fsc_mask & self_bit) != 0ULL;
                if (i_sc) {
                    psc_direct[i] = ((po_tc[i] | hb[i] | co_m[i] | fr_m[i]) & sc_mask) & ~self_bit;
                    sc_cofr[i] = tmp1[i];
                }
                if (i_fsc) {
                    fsc_hb[i] = hb[i];
                    fsc_eco[i] = eco[i];
                }
                hb_fsc[i] = hb[i] & fsc_mask;
                cofr_sc[i] = tmp1[i] & sc_mask;
                eco_fsc[i] = eco[i] & fsc_mask;
            }
            alignas(64) uint64_t p1[WMC_MAX_EVENTS];
            alignas(64) uint64_t p2[WMC_MAX_EVENTS];
            alignas(64) uint64_t p3a[WMC_MAX_EVENTS];
            alignas(64) uint64_t p3[WMC_MAX_EVENTS];
            alignas(64) uint64_t p4[WMC_MAX_EVENTS];
            alignas(64) uint64_t p5[WMC_MAX_EVENTS];
            alignas(64) uint64_t psc[WMC_MAX_EVENTS];
            mat_mul(fsc_hb, cofr_sc, n, p1);
            mat_mul(sc_cofr, hb_fsc, n, p2);
            mat_mul(fsc_hb, eco, n, p3a);
            mat_mul(p3a, hb_fsc, n, p3);
            mat_mul(fsc_eco, hb_fsc, n, p4);
            mat_mul(fsc_hb, eco_fsc, n, p5);
            mat_or(psc_direct, p1, n, psc);
            mat_or(psc, p2, n, psc);
            mat_or(psc, p3, n, psc);
            mat_or(psc, p4, n, psc);
            mat_or(psc, p5, n, psc);
            for (int32_t i = 0; i < n; ++i) {
                uint64_t self_bit = 1ULL << static_cast<uint32_t>(i);
                if ((sc_mask & self_bit) != 0ULL) {
                    psc[i] = (psc[i] & sc_mask) & ~self_bit;
                } else {
                    psc[i] = 0ULL;
                }
            }
            model_cons = !has_data_race && ra_ok && (wmc_has_cycle_bitset64(psc, n) == 0);
        }
    } else if (model_id == WMC_MODEL_ARMV8_MCA) {
        alignas(64) uint64_t bob[WMC_MAX_EVENTS];
        zero_mat(bob);
        for (int32_t u = 0; u < n; ++u) {
            const WmcEvent& eu = g->events[u];
            if (!is_mem_op(eu.kind)) continue;
            uint64_t prow = po_tc[u];
            while (prow != 0ULL) {
#if defined(_MSC_VER)
                unsigned long idx = 0;
                _BitScanForward64(&idx, prow);
                int32_t v = static_cast<int32_t>(idx);
#else
                int32_t v = __builtin_ctzll(prow);
#endif
                const WmcEvent& ev = g->events[v];
                if (is_mem_op(ev.kind)) {
                    bool keep =
                        has_fence_between(po_tc, u, v, full_fence_mask, n) ||
                        (is_read_like(eu.kind) && has_fence_between(po_tc, u, v, load_fence_mask, n)) ||
                        (is_write_like(eu.kind) && is_write_like(ev.kind) &&
                         has_fence_between(po_tc, u, v, store_fence_mask, n)) ||
                        (is_read_like(eu.kind) && is_acquire_ord(eu.order)) ||
                        (is_write_like(ev.kind) && is_release_ord(ev.order)) ||
                        (is_write_like(eu.kind) && is_seq_cst_ord(eu.order) &&
                         is_read_like(ev.kind) && is_seq_cst_ord(ev.order));
                    if (keep) bob[u] |= (1ULL << static_cast<uint32_t>(v));
                }
                prow &= (prow - 1ULL);
            }
        }
        alignas(64) uint64_t obs[WMC_MAX_EVENTS];
        alignas(64) uint64_t dep_bob[WMC_MAX_EVENTS];
        alignas(64) uint64_t comb[WMC_MAX_EVENTS];
        mat_or(rfe_m, tmp1, n, obs);
        mat_or(dep_m, bob, n, dep_bob);
        mat_or(obs, dep_bob, n, comb);
        model_cons = uniproc && nta && (wmc_has_cycle_bitset64(comb, n) == 0);
    } else if (model_id == WMC_MODEL_OCAML) {
        uint64_t atom_mask = 0ULL;
        for (int32_t i = 0; i < n; ++i) {
            if (is_ocaml_atomic(g->events[i])) {
                atom_mask |= (1ULL << static_cast<uint32_t>(i));
            }
        }
        alignas(64) uint64_t sw_ocaml[WMC_MAX_EVENTS];
        alignas(64) uint64_t atom_sc[WMC_MAX_EVENTS];
        zero_mat(sw_ocaml);
        zero_mat(atom_sc);
        for (int32_t u = 0; u < n; ++u) {
            if ((atom_mask >> static_cast<uint32_t>(u)) & 1ULL) {
                sw_ocaml[u] = rf_m[u] & atom_mask;
                atom_sc[u] = (po_tc[u] | rf_m[u] | co_m[u] | fr_m[u]) & atom_mask;
            }
        }
        alignas(64) uint64_t po_sw[WMC_MAX_EVENTS];
        alignas(64) uint64_t hb[WMC_MAX_EVENTS];
        alignas(64) uint64_t eco[WMC_MAX_EVENTS];
        mat_or(po_m, sw_ocaml, n, po_sw);
        wmc_tc_bitset64(po_sw, n, hb);
        wmc_tc_bitset64(tmp2, n, eco);
        model_cons = nta && !has_diag(hb, n) && !has_compose_loop(hb, eco, n) &&
                     (wmc_has_cycle_bitset64(atom_sc, n) == 0);
    } else {
        /* WMC_MODEL_RLX_UNSAFE */
        model_cons = uniproc;
    }

    const bool pc = is_prefix_closed_model(model_id);
    const bool weak_viol = model_cons && !sc_cons;
    const int32_t verdict = !pc
        ? WMC_VERDICT_UNDECIDABLE_MODEL
        : (weak_viol ? WMC_VERDICT_NON_ROBUST : WMC_VERDICT_ROBUST);

    out->prefix_closed = pc ? 1 : 0;
    out->sc_consistent = sc_cons ? 1 : 0;
    out->model_consistent = model_cons ? 1 : 0;
    out->weak_violation = weak_viol ? 1 : 0;
    out->has_data_race = has_data_race ? 1 : 0;
    out->verdict = verdict;
    for (int32_t i = 0; i < WMC_MAX_EVENTS; ++i) {
        out->fr[i] = fr_m[i];
    }

    /* Deterministic canonical SHA-256 certificate digest over graph + model + verdict */
    Sha256Ctx sha;
    sha.init();
    const char tag[] = "WEAKMEMCERT-V1.0.0-CERT";
    sha.update(reinterpret_cast<const uint8_t*>(tag), sizeof(tag) - 1);
    put_le32(sha, static_cast<uint32_t>(model_id));
    put_le32(sha, static_cast<uint32_t>(n));
    for (int32_t i = 0; i < n; ++i) {
        put_le32(sha, g->events[i].eid);
        put_le32(sha, g->events[i].tid);
        put_le32(sha, g->events[i].loc);
        put_le32(sha, g->events[i].kind);
        put_le32(sha, g->events[i].order);
        put_le32(sha, g->events[i].fence_kind);
    }
    for (int32_t i = 0; i < n; ++i) put_le64(sha, po_m[i]);
    for (int32_t i = 0; i < n; ++i) put_le64(sha, rf_m[i]);
    for (int32_t i = 0; i < n; ++i) put_le64(sha, co_m[i]);
    for (int32_t i = 0; i < n; ++i) put_le64(sha, dep_m[i]);
    for (int32_t i = 0; i < n; ++i) put_le64(sha, fr_m[i]);
    put_le32(sha, static_cast<uint32_t>(out->prefix_closed));
    put_le32(sha, static_cast<uint32_t>(out->sc_consistent));
    put_le32(sha, static_cast<uint32_t>(out->model_consistent));
    put_le32(sha, static_cast<uint32_t>(out->weak_violation));
    put_le32(sha, static_cast<uint32_t>(out->verdict));
    sha.finish(out->cert_sha256);

    return 0;
}

WMC_API void wmc_sha256(const uint8_t* data, uint64_t len, uint8_t out_digest[32]) {
    Sha256Ctx sha;
    sha.init();
    if (data && len > 0) {
        sha.update(data, len);
    }
    sha.finish(out_digest);
}

WMC_API uint64_t wmc_bench_batch_tc(
    const uint64_t* graphs_flat,
    int32_t num_graphs,
    int32_t n,
    int32_t repeats,
    uint64_t* checksum_out
) {
    if (!graphs_flat || num_graphs <= 0 || !is_valid_n(n) || repeats <= 0) return 0;
    alignas(64) uint64_t tc[WMC_MAX_EVENTS];
    uint64_t acc = 0ULL;
    auto t0 = std::chrono::steady_clock::now();
    for (int32_t r = 0; r < repeats; ++r) {
        for (int32_t g = 0; g < num_graphs; ++g) {
            wmc_tc_bitset64(graphs_flat + static_cast<size_t>(g) * WMC_MAX_EVENTS, n, tc);
            acc ^= tc[0] + static_cast<uint64_t>(has_diag(tc, n));
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    if (checksum_out) *checksum_out = acc;
    return static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count()
    );
}

WMC_API uint64_t wmc_bench_batch_kat(
    const WmcGraph* graphs,
    const int32_t* model_ids,
    int32_t num_graphs,
    int32_t repeats,
    uint64_t* checksum_out
) {
    if (!graphs || !model_ids || num_graphs <= 0 || repeats <= 0) return 0;
    WmcEvalResult res{};
    uint64_t acc = 0ULL;
    auto t0 = std::chrono::steady_clock::now();
    for (int32_t r = 0; r < repeats; ++r) {
        for (int32_t g = 0; g < num_graphs; ++g) {
            wmc_eval_kat_graph(&graphs[g], model_ids[g], &res);
            acc += static_cast<uint64_t>(res.verdict + (res.weak_violation << 2));
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    if (checksum_out) *checksum_out = acc;
    return static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count()
    );
}

}  // extern "C"
