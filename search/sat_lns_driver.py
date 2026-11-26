#!/usr/bin/env python3
"""
sat_lns_driver.py — Parallel CaDiCaL 1.9.5 SAT-LNS Campaign Runner for AES S-Box MC <= 31
and MC = 32 @ AND-depth <= 4.

Pipeline per job:
  1. Calls search_core.exe --sat-lns to generate compact DIMACS CNF with symmetry breaking
     and optional exact global depth-layer constraints.
  2. Solves CNF in-process with native C++ CaDiCaL 1.9.5 (pysat) with configurable timeout.
  3. On SAT: writes DIMACS model, invokes search_core.exe --decode-sat to splice into the
     full circuit, verifies 256/256 bit-exactness, emits Witness.lean, and runs
     `lake env lean Witness.lean` for zero-trust Lean 4 kernel certification.
"""

import argparse
import concurrent.futures
import os
import subprocess
import sys
import threading
import time
from dataclasses import dataclass
from typing import List, Optional

from pysat.formula import CNF
from pysat.solvers import Cadical195


@dataclass
class LnsJob:
    name: str
    seed: str           # "bp32" or "bp33d4"
    window: str         # e.g. "9-14" or "15,16,17,24,25,26"
    target: int         # w'
    layers: str = ""    # optional CSV of per-gate max global depth
    extra: str = ""     # optional extra exposed wire indices
    extra_auto: int = 0
    timeout_s: float = 60.0


def solve_cnf_with_timeout(cnf_path: str, timeout_s: float):
    formula = CNF(from_file=cnf_path)
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=formula.clauses) as solver:
        timer = threading.Timer(timeout_s, solver.interrupt)
        timer.start()
        try:
            res = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        elapsed = time.perf_counter() - t0
        if res is True:
            return "SAT", solver.get_model(), elapsed, formula.nv, len(formula.clauses)
        elif res is False:
            return "UNSAT", None, elapsed, formula.nv, len(formula.clauses)
        else:
            return "TIMEOUT", None, elapsed, formula.nv, len(formula.clauses)


def run_job(job: LnsJob, workdir: str) -> dict:
    os.makedirs(workdir, exist_ok=True)
    cnf_path = os.path.join(workdir, f"{job.name}.cnf")
    model_path = os.path.join(workdir, f"{job.name}.model")

    cmd = [
        os.path.abspath("search_core.exe"),
        "--sat-lns",
        "--seed", job.seed,
        "--window", job.window,
        "--target", str(job.target),
        "--out", cnf_path,
    ]
    if job.layers:
        cmd += ["--layers", job.layers]
    if job.extra:
        cmd += ["--extra", job.extra]
    if job.extra_auto > 0:
        cmd += ["--extra-auto", str(job.extra_auto)]

    gen = subprocess.run(cmd, capture_output=True, text=True)
    if gen.returncode != 0:
        return {"name": job.name, "status": "GEN_ERROR", "error": gen.stderr.strip()}

    status, model, elapsed, nv, nc = solve_cnf_with_timeout(cnf_path, job.timeout_s)
    result = {
        "name": job.name,
        "seed": job.seed,
        "window": job.window,
        "target": job.target,
        "layers": job.layers,
        "status": status,
        "elapsed": elapsed,
        "nv": nv,
        "nc": nc,
    }

    if status == "SAT" and model is not None:
        with open(model_path, "w") as f:
            f.write("s SATISFIABLE\n")
            f.write("v " + " ".join(str(lit) for lit in model) + " 0\n")

        witness_lean = f"Witness_{job.name}.lean"
        dec_cmd = [
            os.path.abspath("search_core.exe"),
            "--decode-sat",
            "--seed", job.seed,
            "--cnf", cnf_path,
            "--model", model_path,
            "--emit", witness_lean,
        ]
        dec = subprocess.run(dec_cmd, capture_output=True, text=True)
        result["decode_rc"] = dec.returncode
        result["decode_out"] = dec.stdout.strip()
        if dec.returncode == 0:
            # Automatically kernel-verify in Lean 4!
            lean_chk = subprocess.run(
                ["lake", "env", "lean", witness_lean],
                capture_output=True,
                text=True,
            )
            result["lean_rc"] = lean_chk.returncode
            result["lean_out"] = (lean_chk.stdout + "\n" + lean_chk.stderr).strip()
            result["witness_file"] = witness_lean

    return result


def build_campaign_jobs(suite: str, timeout_s: float) -> List[LnsJob]:
    if suite == "sanity":
        # Known-SAT w -> w test to validate full CNF -> CaDiCaL -> decode -> Lean 4 pipeline
        return [
            LnsJob("sanity_bp33_out3", "bp33d4", "15,16,17", 3, layers="4,4,4", timeout_s=timeout_s),
        ]

    jobs: List[LnsJob] = []

    if suite in ("depth4", "all"):
        # Target: MC = 32 @ AND-depth <= 4 (beating April 2026 Bolzer-Duval-Minier 33-AND depth-4!)
        jobs += [
            # 1. Compress bp33d4 Delta^-1 (6 -> 5) preserving depth <= 3, exposing ALL 17 raw A*B + X wires!
            LnsJob("d4_inv4_22333", "bp33d4", "9-14", 5, layers="2,2,3,3,3", timeout_s=timeout_s),
            LnsJob("d4_inv4_23333", "bp33d4", "9-14", 5, layers="2,3,3,3,3", timeout_s=timeout_s),
            # 2. Joint cross-nibble output-layer compression (6 -> 5) at pure depth-4 (parallel layer!)
            LnsJob("d4_out_pair0", "bp33d4", "15,16,17,24,25,26", 5, layers="4,4,4,4,4", timeout_s=timeout_s),
            LnsJob("d4_out_pair1", "bp33d4", "18,19,20,27,28,29", 5, layers="4,4,4,4,4", timeout_s=timeout_s),
            LnsJob("d4_out_pair2", "bp33d4", "21,22,23,30,31,32", 5, layers="4,4,4,4,4", timeout_s=timeout_s),
            # 3. A*B / Delta^-1 layer-1+2 seam compression (5 -> 4) preserving depth <= 2
            LnsJob("d4_seam_ab0", "bp33d4", "0,1,2,9,10", 4, layers="1,1,2,2", timeout_s=timeout_s),
            LnsJob("d4_seam_ab1", "bp33d4", "3,4,5,9,10", 4, layers="1,1,2,2", timeout_s=timeout_s),
            LnsJob("d4_seam_ab2", "bp33d4", "6,7,8,9,10", 4, layers="1,1,2,2", timeout_s=timeout_s),
            LnsJob("d4_seam_ab0_1112", "bp33d4", "0,1,2,9,10", 4, layers="1,1,1,2", timeout_s=timeout_s),
            # 4. Pure depth-1 A*B compression (9 -> 8? No, test 6-gate sub-windows of A*B!)
            LnsJob("d4_ab_05", "bp33d4", "0-5", 5, layers="1,1,1,1,1", timeout_s=timeout_s),
            # 5. Compress bp32 depth-5 -> depth-4 on W1 = [12,18,19,27,28] (5 -> 5 at depth <= 4!)
            LnsJob("d4_bp32_w1_5to5", "bp32", "12,18,19,27,28", 5, layers="3,4,4,4,4", timeout_s=timeout_s),
            LnsJob("d4_bp32_w1p_5to5", "bp32", "13,15,16,24,25", 5, layers="3,4,4,4,4", timeout_s=timeout_s),
        ]

    if suite in ("mc31", "all"):
        # Target: MC <= 31 (breaking Boyar-Peralta 32-AND bound!)
        jobs += [
            # 1. Escape MC(inv4)=5 by exposing all 17 raw A*B + X wires (5 -> 4)
            LnsJob("mc31_inv4_5to4", "bp32", "9-13", 4, timeout_s=timeout_s),
            # 2. Joint A*Delta^-1 / B*Delta^-1 cross-nibble sharing (6 -> 5, parallel & general)
            LnsJob("mc31_out_pair0_par", "bp32", "14,15,16,23,24,25", 5, layers="5,5,5,5,5", timeout_s=timeout_s),
            LnsJob("mc31_out_pair1_par", "bp32", "17,18,19,26,27,28", 5, layers="5,5,5,5,5", timeout_s=timeout_s),
            LnsJob("mc31_out_pair2_par", "bp32", "20,21,22,29,30,31", 5, layers="5,5,5,5,5", timeout_s=timeout_s),
            LnsJob("mc31_out_pair0_gen", "bp32", "14,15,16,23,24,25", 5, timeout_s=timeout_s),
            # 3. Cross-boundary A*B / Delta^-1 seams (6 -> 5)
            LnsJob("mc31_seam_ab0", "bp32", "0,1,2,9,10,11", 5, timeout_s=timeout_s),
            LnsJob("mc31_seam_ab1", "bp32", "3,4,5,9,10,11", 5, timeout_s=timeout_s),
            LnsJob("mc31_seam_ab2", "bp32", "6,7,8,9,10,11", 5, timeout_s=timeout_s),
            # 4. Cross-boundary Delta^-1 / output-mul seams (6 -> 5)
            LnsJob("mc31_seam_inv_out0", "bp32", "12,18,19,27,28", 4, timeout_s=timeout_s),
            LnsJob("mc31_seam_inv_out1", "bp32", "13,15,16,24,25", 4, timeout_s=timeout_s),
        ]

    return jobs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", choices=["sanity", "depth4", "mc31", "all"], default="all")
    ap.add_argument("--timeout", type=float, default=30.0, help="Per-job SAT timeout (seconds)")
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 4) // 2))
    ap.add_argument("--workdir", default="lns_runs")
    args = ap.parse_args()

    jobs = build_campaign_jobs(args.suite, args.timeout)
    print(f"=== SAT-LNS Campaign: suite={args.suite}, jobs={len(jobs)}, "
          f"workers={args.workers}, timeout={args.timeout}s ===")

    t_start = time.perf_counter()
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(run_job, j, args.workdir): j for j in jobs}
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            if r["status"] == "GEN_ERROR":
                print(f"  [ERR]     {r['name']:22s} | {r['error']}", flush=True)
                continue
            extra = ""
            if r["status"] == "SAT":
                extra = f" | DECODE_RC={r.get('decode_rc')} LEAN_RC={r.get('lean_rc')} :: {r.get('decode_out','')}"
            print(
                f"  [{r['status']:7s}] {r['name']:22s} | {r['seed']:6s} W={r['window']:18s} "
                f"-> {r['target']} ({r['layers'] or 'free':9s}) | "
                f"{r['nv']:6d}v/{r['nc']:7d}c | {r['elapsed']:6.2f}s{extra}",
                flush=True,
            )
            if r["status"] == "SAT" and r.get("lean_rc") == 0:
                print(f"    >>> KERNEL-VERIFIED LEAN 4 WITNESS: {r['witness_file']}\n{r.get('lean_out','')}", flush=True)

    print(f"=== Campaign finished in {time.perf_counter() - t_start:.2f}s ===")


if __name__ == "__main__":
    main()
