/*
 * WeakMemCert v1.0.0 — Live C++20 <atomic> Hardware Litmus Verifier (litmus_runner.cpp)
 *
 * Executes real multi-threaded C++20 <atomic> litmus protocols on live x86-64 silicon
 * to close the 4th leg of the 4-way semantic-fidelity guard:
 *   Lean 4.37.0 <-> C++20/AVX-512F DLL <-> Python/Z3 <-> Live C++20 <atomic> Execution.
 *
 * Strictly 0 B GPU, zero third-party dependencies, deterministic JSON stdout.
 */

#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <thread>

namespace {

struct alignas(64) PaddedAtomicInt {
    std::atomic<int> v{0};
};

struct alignas(64) PaddedAtomicU64 {
    std::atomic<uint64_t> v{0};
};

struct LitmusStats {
    std::string name;
    int iterations;
    int weak_observed;
    bool model_allows_on_x86_tso;
    bool sound_subset_of_model;
};

/* Spin-wait synchronization using acquire-release epoch counter for tight race overlap. */
struct TwoThreadSync {
    alignas(64) std::atomic<int> go{0};
    alignas(64) std::atomic<int> done1{0};
    alignas(64) std::atomic<int> done2{0};
};

/* 1. Store-Buffering (SB): unfenced (relaxed W->R) vs dual MFENCE (seq_cst fence). */
LitmusStats run_sb(int iters, bool dual_fence) {
    PaddedAtomicInt x, y;
    int r1 = 0, r2 = 0;
    TwoThreadSync sync;
    std::atomic<bool> stop{false};

    std::thread t1([&]() {
        int last = 0;
        while (true) {
            int g = sync.go.load(std::memory_order_acquire);
            while (g == last) {
                if (stop.load(std::memory_order_relaxed)) return;
                g = sync.go.load(std::memory_order_acquire);
            }
            last = g;
            x.v.store(1, std::memory_order_relaxed);
            if (dual_fence) {
                std::atomic_thread_fence(std::memory_order_seq_cst);
            }
            r1 = y.v.load(std::memory_order_relaxed);
            sync.done1.store(last, std::memory_order_release);
        }
    });

    std::thread t2([&]() {
        int last = 0;
        while (true) {
            int g = sync.go.load(std::memory_order_acquire);
            while (g == last) {
                if (stop.load(std::memory_order_relaxed)) return;
                g = sync.go.load(std::memory_order_acquire);
            }
            last = g;
            y.v.store(1, std::memory_order_relaxed);
            if (dual_fence) {
                std::atomic_thread_fence(std::memory_order_seq_cst);
            }
            r2 = x.v.load(std::memory_order_relaxed);
            sync.done2.store(last, std::memory_order_release);
        }
    });

    int weak = 0;
    for (int i = 1; i <= iters; ++i) {
        x.v.store(0, std::memory_order_relaxed);
        y.v.store(0, std::memory_order_relaxed);
        std::atomic_thread_fence(std::memory_order_seq_cst);
        sync.go.store(i, std::memory_order_release);
        while (sync.done1.load(std::memory_order_acquire) != i) {}
        while (sync.done2.load(std::memory_order_acquire) != i) {}
        if (r1 == 0 && r2 == 0) {
            ++weak;
        }
    }
    stop.store(true, std::memory_order_release);
    t1.join();
    t2.join();

    bool allows = !dual_fence;
    bool sound = allows ? true : (weak == 0);
    return {dual_fence ? "SB_dual_mfence" : "SB_unfenced", iters, weak, allows, sound};
}

/* 2. Message-Passing (MP) with Release/Acquire (WM2). */
LitmusStats run_mp_rel_acq(int iters) {
    PaddedAtomicInt data, flag;
    int r_flag = 0, r_data = 0;
    TwoThreadSync sync;
    std::atomic<bool> stop{false};

    std::thread t1([&]() {
        int last = 0;
        while (true) {
            int g = sync.go.load(std::memory_order_acquire);
            while (g == last) {
                if (stop.load(std::memory_order_relaxed)) return;
                g = sync.go.load(std::memory_order_acquire);
            }
            last = g;
            data.v.store(42, std::memory_order_relaxed);
            flag.v.store(1, std::memory_order_release);
            sync.done1.store(last, std::memory_order_release);
        }
    });

    std::thread t2([&]() {
        int last = 0;
        while (true) {
            int g = sync.go.load(std::memory_order_acquire);
            while (g == last) {
                if (stop.load(std::memory_order_relaxed)) return;
                g = sync.go.load(std::memory_order_acquire);
            }
            last = g;
            r_flag = flag.v.load(std::memory_order_acquire);
            r_data = data.v.load(std::memory_order_relaxed);
            sync.done2.store(last, std::memory_order_release);
        }
    });

    int weak = 0;
    for (int i = 1; i <= iters; ++i) {
        data.v.store(0, std::memory_order_relaxed);
        flag.v.store(0, std::memory_order_relaxed);
        std::atomic_thread_fence(std::memory_order_seq_cst);
        sync.go.store(i, std::memory_order_release);
        while (sync.done1.load(std::memory_order_acquire) != i) {}
        while (sync.done2.load(std::memory_order_acquire) != i) {}
        if (r_flag == 1 && r_data == 0) {
            ++weak;
        }
    }
    stop.store(true, std::memory_order_release);
    t1.join();
    t2.join();
    return {"MP_rel_acq", iters, weak, false, weak == 0};
}

/* 3. Load-Buffering (LB) relaxed (forbidden under RC11 NTA & x86-TSO, WM4). */
LitmusStats run_lb_relaxed(int iters) {
    PaddedAtomicInt x, y;
    int r1 = 0, r2 = 0;
    TwoThreadSync sync;
    std::atomic<bool> stop{false};

    std::thread t1([&]() {
        int last = 0;
        while (true) {
            int g = sync.go.load(std::memory_order_acquire);
            while (g == last) {
                if (stop.load(std::memory_order_relaxed)) return;
                g = sync.go.load(std::memory_order_acquire);
            }
            last = g;
            r1 = x.v.load(std::memory_order_relaxed);
            y.v.store(1, std::memory_order_relaxed);
            sync.done1.store(last, std::memory_order_release);
        }
    });

    std::thread t2([&]() {
        int last = 0;
        while (true) {
            int g = sync.go.load(std::memory_order_acquire);
            while (g == last) {
                if (stop.load(std::memory_order_relaxed)) return;
                g = sync.go.load(std::memory_order_acquire);
            }
            last = g;
            r2 = y.v.load(std::memory_order_relaxed);
            x.v.store(1, std::memory_order_relaxed);
            sync.done2.store(last, std::memory_order_release);
        }
    });

    int weak = 0;
    for (int i = 1; i <= iters; ++i) {
        x.v.store(0, std::memory_order_relaxed);
        y.v.store(0, std::memory_order_relaxed);
        std::atomic_thread_fence(std::memory_order_seq_cst);
        sync.go.store(i, std::memory_order_release);
        while (sync.done1.load(std::memory_order_acquire) != i) {}
        while (sync.done2.load(std::memory_order_acquire) != i) {}
        if (r1 == 1 && r2 == 1) {
            ++weak;
        }
    }
    stop.store(true, std::memory_order_release);
    t1.join();
    t2.join();
    return {"LB_relaxed_tso_rc11", iters, weak, false, weak == 0};
}

/* 4. IRIW with SeqCst (WM3, 4 threads). */
LitmusStats run_iriw_seq_cst(int iters) {
    PaddedAtomicInt x, y;
    int r3x = 0, r3y = 0, r4y = 0, r4x = 0;
    alignas(64) std::atomic<int> go{0};
    alignas(64) std::atomic<int> d1{0}, d2{0}, d3{0}, d4{0};
    std::atomic<bool> stop{false};

    auto wait_go = [&](int& last) -> bool {
        int g = go.load(std::memory_order_acquire);
        while (g == last) {
            if (stop.load(std::memory_order_relaxed)) return false;
            g = go.load(std::memory_order_acquire);
        }
        last = g;
        return true;
    };

    std::thread t1([&]() {
        int last = 0;
        while (wait_go(last)) {
            x.v.store(1, std::memory_order_seq_cst);
            d1.store(last, std::memory_order_release);
        }
    });
    std::thread t2([&]() {
        int last = 0;
        while (wait_go(last)) {
            y.v.store(1, std::memory_order_seq_cst);
            d2.store(last, std::memory_order_release);
        }
    });
    std::thread t3([&]() {
        int last = 0;
        while (wait_go(last)) {
            r3x = x.v.load(std::memory_order_seq_cst);
            r3y = y.v.load(std::memory_order_seq_cst);
            d3.store(last, std::memory_order_release);
        }
    });
    std::thread t4([&]() {
        int last = 0;
        while (wait_go(last)) {
            r4y = y.v.load(std::memory_order_seq_cst);
            r4x = x.v.load(std::memory_order_seq_cst);
            d4.store(last, std::memory_order_release);
        }
    });

    int weak = 0;
    for (int i = 1; i <= iters; ++i) {
        x.v.store(0, std::memory_order_relaxed);
        y.v.store(0, std::memory_order_relaxed);
        std::atomic_thread_fence(std::memory_order_seq_cst);
        go.store(i, std::memory_order_release);
        while (d1.load(std::memory_order_acquire) != i) {}
        while (d2.load(std::memory_order_acquire) != i) {}
        while (d3.load(std::memory_order_acquire) != i) {}
        while (d4.load(std::memory_order_acquire) != i) {}
        if (r3x == 1 && r3y == 0 && r4y == 1 && r4x == 0) {
            ++weak;
        }
    }
    stop.store(true, std::memory_order_release);
    t1.join(); t2.join(); t3.join(); t4.join();
    return {"IRIW_seq_cst", iters, weak, false, weak == 0};
}

/* 5. KeyMend Clipboard-Restore Generation Handshake Replay (AcqRel + Release/Acquire). */
LitmusStats run_keymend_handshake(int iters) {
    PaddedAtomicInt backup_payload;
    PaddedAtomicU64 restore_gen;
    PaddedAtomicInt clip_seq;
    int observed_stale = 0;
    TwoThreadSync sync;
    std::atomic<bool> stop{false};

    std::thread producer([&]() {
        int last = 0;
        while (true) {
            int g = sync.go.load(std::memory_order_acquire);
            while (g == last) {
                if (stop.load(std::memory_order_relaxed)) return;
                g = sync.go.load(std::memory_order_acquire);
            }
            last = g;
            backup_payload.v.store(last, std::memory_order_relaxed);
            restore_gen.v.fetch_add(1, std::memory_order_acq_rel);
            clip_seq.v.store(last, std::memory_order_release);
            sync.done1.store(last, std::memory_order_release);
        }
    });

    std::thread worker([&]() {
        int last = 0;
        while (true) {
            int g = sync.go.load(std::memory_order_acquire);
            while (g == last) {
                if (stop.load(std::memory_order_relaxed)) return;
                g = sync.go.load(std::memory_order_acquire);
            }
            last = g;
            uint64_t gen = restore_gen.v.load(std::memory_order_acquire);
            int seq = clip_seq.v.load(std::memory_order_acquire);
            int payload = backup_payload.v.load(std::memory_order_relaxed);
            if ((gen >= static_cast<uint64_t>(last) || seq == last) && payload != last) {
                ++observed_stale;
            }
            sync.done2.store(last, std::memory_order_release);
        }
    });

    for (int i = 1; i <= iters; ++i) {
        backup_payload.v.store(0, std::memory_order_relaxed);
        std::atomic_thread_fence(std::memory_order_seq_cst);
        sync.go.store(i, std::memory_order_release);
        while (sync.done1.load(std::memory_order_acquire) != i) {}
        while (sync.done2.load(std::memory_order_acquire) != i) {}
    }
    stop.store(true, std::memory_order_release);
    producer.join();
    worker.join();
    return {"KeyMend_acqrel_handshake", iters, observed_stale, false, observed_stale == 0};
}

}  // namespace

int main(int argc, char** argv) {
    int iters = 40000;
    if (argc >= 2) {
        int parsed = std::atoi(argv[1]);
        if (parsed >= 1000 && parsed <= 5000000) {
            iters = parsed;
        }
    }

    LitmusStats results[6] = {
        run_sb(iters, false),
        run_sb(iters, true),
        run_mp_rel_acq(iters),
        run_lb_relaxed(iters),
        run_iriw_seq_cst(iters / 2),
        run_keymend_handshake(iters)
    };

    bool all_sound = true;
    for (const auto& r : results) {
        if (!r.sound_subset_of_model) all_sound = false;
    }

    std::cout << "{\n";
    std::cout << "  \"schema_version\": \"weakmemcert.litmus_runner.v1\",\n";
    std::cout << "  \"iterations\": " << iters << ",\n";
    std::cout << "  \"all_sound_subset\": " << (all_sound ? "true" : "false") << ",\n";
    std::cout << "  \"tests\": [\n";
    for (int i = 0; i < 6; ++i) {
        const auto& r = results[i];
        std::cout << "    {\"name\": \"" << r.name << "\""
                  << ", \"iterations\": " << r.iterations
                  << ", \"weak_observed\": " << r.weak_observed
                  << ", \"model_allows_on_x86_tso\": " << (r.model_allows_on_x86_tso ? "true" : "false")
                  << ", \"sound_subset_of_model\": " << (r.sound_subset_of_model ? "true" : "false")
                  << "}" << (i + 1 < 6 ? "," : "") << "\n";
    }
    std::cout << "  ]\n";
    std::cout << "}\n";
    return all_sound ? 0 : 1;
}
