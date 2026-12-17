"""WeakMemCert v1.0.0 — ctypes Native Bridge for C++20/AVX-512F DLL & Live Litmus Runner.

Matches the frozen C-ABI in `csrc/weakmemcert_core.h` byte-for-byte.
Strictly 0 B GPU (pure CPU x86-64 / AVX-512F).
"""

from __future__ import annotations

import ctypes
import json
import os
import shutil
import subprocess
from functools import lru_cache
from pathlib import Path
from typing import Any

from weakmemcert.ir import (
    CheckVerdict,
    EvalResult,
    ExecGraph,
    ModelKind,
    bitrows_to_edges,
    edges_to_bitrows,
)

WMC_MAX_EVENTS = 64


class WmcEvent(ctypes.Structure):
    _fields_ = [
        ("eid", ctypes.c_uint32),
        ("tid", ctypes.c_uint32),
        ("loc", ctypes.c_uint32),
        ("kind", ctypes.c_uint32),
        ("order", ctypes.c_uint32),
        ("fence_kind", ctypes.c_uint32),
    ]


class WmcGraph(ctypes.Structure):
    _fields_ = [
        ("num_events", ctypes.c_int32),
        ("events", WmcEvent * WMC_MAX_EVENTS),
        ("po", ctypes.c_uint64 * WMC_MAX_EVENTS),
        ("rf", ctypes.c_uint64 * WMC_MAX_EVENTS),
        ("co", ctypes.c_uint64 * WMC_MAX_EVENTS),
        ("dep", ctypes.c_uint64 * WMC_MAX_EVENTS),
    ]


class WmcEvalResult(ctypes.Structure):
    _fields_ = [
        ("prefix_closed", ctypes.c_int32),
        ("sc_consistent", ctypes.c_int32),
        ("model_consistent", ctypes.c_int32),
        ("weak_violation", ctypes.c_int32),
        ("has_data_race", ctypes.c_int32),
        ("verdict", ctypes.c_int32),
        ("fr", ctypes.c_uint64 * WMC_MAX_EVENTS),
        ("cert_sha256", ctypes.c_uint8 * 32),
    ]


def repo_root() -> Path:
    return Path(__file__).resolve().parents[2]


def default_dll_path(root: Path | None = None) -> Path:
    base = root or repo_root()
    return base / "artifacts" / "build" / "weakmemcert_core.dll"


def default_litmus_exe_path(root: Path | None = None) -> Path:
    base = root or repo_root()
    return base / "artifacts" / "build" / "litmus_runner.exe"


def _find_vcvars64() -> Path:
    candidates = [
        Path(
            r"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools"
            r"\VC\Auxiliary\Build\vcvars64.bat"
        ),
        Path(
            r"C:\Program Files\Microsoft Visual Studio\2022\Community"
            r"\VC\Auxiliary\Build\vcvars64.bat"
        ),
        Path(
            r"C:\Program Files\Microsoft Visual Studio\2022\Professional"
            r"\VC\Auxiliary\Build\vcvars64.bat"
        ),
        Path(
            r"C:\Program Files\Microsoft Visual Studio\2022\Enterprise"
            r"\VC\Auxiliary\Build\vcvars64.bat"
        ),
    ]
    for p in candidates:
        if p.is_file():
            return p
    raise FileNotFoundError("Visual Studio 2022 vcvars64.bat not found.")


def build_native_binaries(root: Path | None = None) -> tuple[Path, Path]:
    """Compile zero-dep C++20 shared library and live <atomic> litmus runner (MSVC or g++)."""
    base = root or repo_root()
    build_dir = base / "artifacts" / "build"
    build_dir.mkdir(parents=True, exist_ok=True)
    if os.name != "nt":
        compiler = shutil.which("g++") or shutil.which("clang++")
        if not compiler:
            raise RuntimeError("No C++20 compiler found (g++/clang++)")
        dll_out = default_dll_path(base)
        exe_out = default_litmus_exe_path(base)
        p1 = subprocess.run(
            [
                compiler,
                "-O2",
                "-std=c++20",
                "-shared",
                "-fPIC",
                str(base / "csrc" / "weakmemcert_core.cpp"),
                "-o",
                str(dll_out),
            ],
            cwd=str(base),
            capture_output=True,
            text=True,
            check=False,
        )
        if p1.returncode != 0:
            raise RuntimeError(
                f"POSIX core build failed (rc={p1.returncode}):\n{p1.stdout}\n{p1.stderr}"
            )
        p2 = subprocess.run(
            [
                compiler,
                "-O2",
                "-std=c++20",
                "-pthread",
                str(base / "csrc" / "litmus_runner.cpp"),
                "-o",
                str(exe_out),
            ],
            cwd=str(base),
            capture_output=True,
            text=True,
            check=False,
        )
        if p2.returncode != 0:
            raise RuntimeError(
                f"POSIX litmus_runner build failed (rc={p2.returncode}):\n"
                f"{p2.stdout}\n{p2.stderr}"
            )
        return dll_out, exe_out
    vcvars = _find_vcvars64()

    cmd_str = (
        f'"{vcvars}" >nul && '
        r"cl /nologo /O2 /EHsc /arch:AVX512 /fp:precise /std:c++20 /LD /W3 "
        r"csrc\weakmemcert_core.cpp /Fe:artifacts\build\weakmemcert_core.dll "
        r"/Fo:artifacts\build\weakmemcert_core.obj && "
        r"cl /nologo /O2 /EHsc /arch:AVX512 /fp:precise /std:c++20 /W3 "
        r"csrc\litmus_runner.cpp /Fe:artifacts\build\litmus_runner.exe "
        r"/Fo:artifacts\build\litmus_runner.obj"
    )
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    proc = subprocess.run(
        ["cmd", "/c", cmd_str],
        cwd=str(base),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"MSVC build failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
        )
    return default_dll_path(base), default_litmus_exe_path(base)


def _exec_graph_to_wmc(g: ExecGraph) -> WmcGraph:
    g.validate()
    wg = WmcGraph()
    n = g.num_events
    wg.num_events = n
    for i, ev in enumerate(g.events):
        wg.events[i].eid = ev.eid
        wg.events[i].tid = ev.tid
        wg.events[i].loc = ev.loc
        wg.events[i].kind = int(ev.kind)
        wg.events[i].order = int(ev.order)
        wg.events[i].fence_kind = int(ev.fence_kind)
    po_r = edges_to_bitrows(n, g.po)
    rf_r = edges_to_bitrows(n, g.rf)
    co_r = edges_to_bitrows(n, g.co)
    dep_r = edges_to_bitrows(n, g.dep)
    for i in range(n):
        wg.po[i] = po_r[i]
        wg.rf[i] = rf_r[i]
        wg.co[i] = co_r[i]
        wg.dep[i] = dep_r[i]
    return wg


class NativeCore:
    """Thin typed wrapper over `weakmemcert_core.dll`."""

    def __init__(self, dll_path: Path | None = None) -> None:
        path = dll_path or default_dll_path()
        if not path.is_file():
            build_native_binaries()
        self.dll_path = path
        lib = ctypes.CDLL(str(path))
        self._lib = lib

        lib.wmc_cpu_features.argtypes = []
        lib.wmc_cpu_features.restype = ctypes.c_uint32

        u64_ptr = ctypes.POINTER(ctypes.c_uint64)
        lib.wmc_tc_bitset64.argtypes = [u64_ptr, ctypes.c_int32, u64_ptr]
        lib.wmc_tc_bitset64.restype = ctypes.c_int32

        lib.wmc_has_cycle_bitset64.argtypes = [u64_ptr, ctypes.c_int32]
        lib.wmc_has_cycle_bitset64.restype = ctypes.c_int32

        lib.wmc_dred_retract_bitset64.argtypes = [
            u64_ptr,
            u64_ptr,
            u64_ptr,
            ctypes.c_int32,
            u64_ptr,
        ]
        lib.wmc_dred_retract_bitset64.restype = ctypes.c_int32

        lib.wmc_eval_kat_graph.argtypes = [
            ctypes.POINTER(WmcGraph),
            ctypes.c_int32,
            ctypes.POINTER(WmcEvalResult),
        ]
        lib.wmc_eval_kat_graph.restype = ctypes.c_int32

        lib.wmc_sha256.argtypes = [
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_uint8),
        ]
        lib.wmc_sha256.restype = None

        lib.wmc_bench_batch_tc.argtypes = [
            u64_ptr,
            ctypes.c_int32,
            ctypes.c_int32,
            ctypes.c_int32,
            u64_ptr,
        ]
        lib.wmc_bench_batch_tc.restype = ctypes.c_uint64

        lib.wmc_bench_batch_kat.argtypes = [
            ctypes.POINTER(WmcGraph),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.c_int32,
            ctypes.c_int32,
            u64_ptr,
        ]
        lib.wmc_bench_batch_kat.restype = ctypes.c_uint64

    def cpu_features(self) -> dict[str, Any]:
        flags = int(self._lib.wmc_cpu_features())
        return {
            "raw_flags": flags,
            "compiled_avx512f": bool(flags & 1),
            "runtime_avx512f": bool(flags & 2),
        }

    def tc_bitset64(self, rows: list[int], n: int) -> list[int]:
        arr_in = (ctypes.c_uint64 * WMC_MAX_EVENTS)()
        arr_out = (ctypes.c_uint64 * WMC_MAX_EVENTS)()
        for i in range(n):
            arr_in[i] = rows[i]
        rc = int(self._lib.wmc_tc_bitset64(arr_in, n, arr_out))
        if rc != 0:
            raise ValueError(f"wmc_tc_bitset64 failed with rc={rc}")
        return [int(arr_out[i]) for i in range(n)]

    def has_cycle_bitset64(self, rows: list[int], n: int) -> bool:
        arr_in = (ctypes.c_uint64 * WMC_MAX_EVENTS)()
        for i in range(n):
            arr_in[i] = rows[i]
        rc = int(self._lib.wmc_has_cycle_bitset64(arr_in, n))
        if rc < 0:
            raise ValueError(f"wmc_has_cycle_bitset64 failed with rc={rc}")
        return rc == 1

    def dred_retract_bitset64(
        self,
        base_rows: list[int],
        tc_old: list[int],
        del_rows: list[int],
        n: int,
    ) -> list[int]:
        a_base = (ctypes.c_uint64 * WMC_MAX_EVENTS)()
        a_old = (ctypes.c_uint64 * WMC_MAX_EVENTS)()
        a_del = (ctypes.c_uint64 * WMC_MAX_EVENTS)()
        a_out = (ctypes.c_uint64 * WMC_MAX_EVENTS)()
        for i in range(n):
            a_base[i] = base_rows[i]
            a_old[i] = tc_old[i]
            a_del[i] = del_rows[i]
        rc = int(self._lib.wmc_dred_retract_bitset64(a_base, a_old, a_del, n, a_out))
        if rc != 0:
            raise ValueError(f"wmc_dred_retract_bitset64 failed with rc={rc}")
        return [int(a_out[i]) for i in range(n)]

    def eval_kat_graph(self, g: ExecGraph, model: ModelKind) -> EvalResult:
        wg = _exec_graph_to_wmc(g)
        out = WmcEvalResult()
        rc = int(self._lib.wmc_eval_kat_graph(ctypes.byref(wg), int(model), ctypes.byref(out)))
        if rc != 0:
            raise ValueError(f"wmc_eval_kat_graph failed with rc={rc}")
        fr_rows = [int(out.fr[i]) for i in range(g.num_events)]
        digest = bytes(out.cert_sha256).hex()
        return EvalResult(
            model=model,
            prefix_closed=bool(out.prefix_closed),
            sc_consistent=bool(out.sc_consistent),
            model_consistent=bool(out.model_consistent),
            weak_violation=bool(out.weak_violation),
            has_data_race=bool(out.has_data_race),
            verdict=CheckVerdict(int(out.verdict)),
            fr_edges=bitrows_to_edges(fr_rows, g.num_events),
            cert_sha256=digest,
        )

    def sha256(self, data: bytes) -> str:
        buf = (ctypes.c_uint8 * len(data)).from_buffer_copy(data)
        out = (ctypes.c_uint8 * 32)()
        self._lib.wmc_sha256(buf, len(data), out)
        return bytes(out).hex()

    def bench_batch_tc(
        self,
        graphs_rows: list[list[int]],
        n: int,
        repeats: int,
    ) -> tuple[int, int]:
        num_graphs = len(graphs_rows)
        flat = (ctypes.c_uint64 * (num_graphs * WMC_MAX_EVENTS))()
        for g_idx, rows in enumerate(graphs_rows):
            base = g_idx * WMC_MAX_EVENTS
            for i in range(n):
                flat[base + i] = rows[i]
        chk = ctypes.c_uint64(0)
        elapsed_ns = int(
            self._lib.wmc_bench_batch_tc(flat, num_graphs, n, repeats, ctypes.byref(chk))
        )
        return elapsed_ns, int(chk.value)

    def bench_batch_kat(
        self,
        graphs: list[ExecGraph],
        models: list[ModelKind],
        repeats: int,
    ) -> tuple[int, int]:
        num_graphs = len(graphs)
        w_arr = (WmcGraph * num_graphs)()
        m_arr = (ctypes.c_int32 * num_graphs)()
        for idx, (g, m) in enumerate(zip(graphs, models, strict=True)):
            w_arr[idx] = _exec_graph_to_wmc(g)
            m_arr[idx] = int(m)
        chk = ctypes.c_uint64(0)
        elapsed_ns = int(
            self._lib.wmc_bench_batch_kat(w_arr, m_arr, num_graphs, repeats, ctypes.byref(chk))
        )
        return elapsed_ns, int(chk.value)


@lru_cache(maxsize=1)
def get_native_core() -> NativeCore:
    return NativeCore()


def run_litmus_runner(iters: int = 30_000, exe_path: Path | None = None) -> dict[str, Any]:
    """Execute the live compiled C++20 `<atomic>` litmus runner and parse its JSON report."""
    path = exe_path or default_litmus_exe_path()
    if not path.is_file():
        build_native_binaries()
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    proc = subprocess.run(
        [str(path), str(iters)],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"litmus_runner.exe failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}"
        )
    data = json.loads(proc.stdout)
    assert isinstance(data, dict)
    return data
