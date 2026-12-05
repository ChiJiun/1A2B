#!/usr/bin/env python3
"""
Batch runner for clean-room SPEC.md verification and negative tamper tests.
Writes individual logs to ab-independent-verifier/logs/.
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
RESULTS = BASE / "ab-proof" / "results"
VERIFIER = BASE / "ab-independent-verifier" / "check_abproof_spec.py"
LOGS = BASE / "ab-independent-verifier" / "logs"
LOGS.mkdir(parents=True, exist_ok=True)


def run_one(log_name: str, args: list[str], expect_ok: bool = True) -> tuple[int, str, str]:
    cmd = [sys.executable, str(VERIFIER)] + args
    proc = subprocess.run(cmd, capture_output=True, text=True)
    log_path = LOGS / log_name
    content = (
        f"CMD: {' '.join(cmd)}\n"
        f"EXIT_CODE: {proc.returncode}\n"
        f"--- STDOUT ---\n{proc.stdout}"
        f"--- STDERR ---\n{proc.stderr}"
    )
    log_path.write_text(content, encoding="utf-8")
    ok = (proc.returncode == 0) == expect_ok
    tag = "PASS" if ok else "FAIL"
    first_line = (proc.stdout.strip().splitlines()[:1] or proc.stderr.strip().splitlines()[:1] or [""])[0]
    elapsed_line = ""
    for ln in proc.stdout.splitlines():
        if "elapsed_s:" in ln or "sha256:" in ln:
            elapsed_line += " | " + ln.strip()
    print(f"[{tag}] {log_name:44s} rc={proc.returncode} {first_line}{elapsed_line}")
    return proc.returncode, proc.stdout, proc.stderr


def main() -> int:
    print("=== 1. UPPER CERTIFICATES (p=5, c=5..11) ===")
    upper_certs = [
        ("spec_upper_ab_5_5_d6.log", RESULTS / "ab_5_5" / "ab_5_5_upper_d6.strategy.cert"),
        ("spec_upper_ab_5_6_d6.log", RESULTS / "ab_5_6" / "ab_5_6_upper_d6.strategy.cert"),
        ("spec_upper_ab_5_7_d6.log", RESULTS / "ab_5_7" / "ab_5_7_upper_d6.strategy.cert"),
        ("spec_upper_ab_5_8_d7.log", RESULTS / "ab_5_8" / "ab_5_8_upper_d7.strategy.cert"),
        ("spec_upper_ab_5_9_d7.log", RESULTS / "ab_5_9" / "ab_5_9_upper_d7.strategy.cert"),
        ("spec_upper_ab_5_10_d7.log", RESULTS / "ab_5_10" / "ab_5_10_upper_d7.strategy.cert"),
        ("spec_upper_ab_5_10_d8.log", RESULTS / "ab_5_10" / "ab_5_10_upper_d8.strategy.cert"),
        ("spec_upper_ab_5_11_d8.log", RESULTS / "ab_5_11" / "ab_5_11_upper_d8.strategy.cert"),
    ]
    all_ok = True
    for log_name, cert in upper_certs:
        rc, _, _ = run_one(log_name, ["verify-upper", str(cert)], expect_ok=True)
        if rc != 0:
            all_ok = False

    print("\n=== 2. LOWER CERTIFICATES (CAP-only p=5: c=5,6,7,10,11 + small BASE1/BASE3 certs) ===")
    lower_full_certs = [
        ("spec_lower_ab_5_5_d5.log", RESULTS / "ab_5_5" / "ab_5_5_lower_d5.refute.cert"),
        ("spec_lower_ab_5_6_d5.log", RESULTS / "ab_5_6" / "ab_5_6_lower_d5.refute.cert"),
        ("spec_lower_ab_5_7_d5.log", RESULTS / "ab_5_7" / "ab_5_7_lower_d5.refute.cert"),
        ("spec_lower_ab_5_10_d6.log", RESULTS / "ab_5_10" / "ab_5_10_lower_d6.refute.cert"),
        ("spec_lower_ab_5_11_d6.log", RESULTS / "ab_5_11" / "ab_5_11_lower_d6.refute.cert"),
        # Small validation/comparative certs exercising BASE1 and BASE3 end-to-end
        ("spec_lower_ab_1_2_d1.log", RESULTS / "validation" / "ab_1_2_lower_d1.refute.cert"),
        ("spec_lower_ab_2_2_d1.log", RESULTS / "validation" / "ab_2_2_lower_d1.refute.cert"),
        ("spec_lower_ab_3_8_d5.log", RESULTS / "comparative" / "ab_3_8_lower_d5.refute.cert"),
        ("spec_lower_ab_4_7_d5.log", RESULTS / "comparative" / "ab_4_7_lower_d5.refute.cert"),
    ]
    for log_name, cert in lower_full_certs:
        rc, _, _ = run_one(log_name, ["verify-lower", str(cert)], expect_ok=True)
        if rc != 0:
            all_ok = False

    print("\n=== 3. LOWER CERTIFICATES AUDIT (c=8, 9: syntax + DAG + capacities + CAP + orbit coverage, BASE3 skipped) ===")
    lower_audit_certs = [
        ("spec_audit_lower_ab_5_8_d6.log", RESULTS / "ab_5_8" / "ab_5_8_lower_d6.refute.cert"),
        ("spec_audit_lower_ab_5_9_d6.log", RESULTS / "ab_5_9" / "ab_5_9_lower_d6.refute.cert"),
    ]
    for log_name, cert in lower_audit_certs:
        rc, _, _ = run_one(log_name, ["verify-lower", "--skip-base3", str(cert)], expect_ok=True)
        if rc != 0:
            all_ok = False

    print("\n=== 4. NEGATIVE TAMPER TESTS (must REJECT with exit code != 0) ===")
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)

        # Tamper 1: Corrupted DEPTH in upper cert (claim DEPTH 5 for ab(5,5) which needs 6)
        src_up = (RESULTS / "ab_5_5" / "ab_5_5_upper_d6.strategy.cert").read_text(encoding="utf-8")
        tamper_up_depth = tmp / "tamper_upper_depth.strategy.cert"
        tamper_up_depth.write_text(src_up.replace("DEPTH 6", "DEPTH 5", 1), encoding="utf-8")
        rc, _, _ = run_one(
            "spec_tamper_upper_depth.log",
            ["verify-upper", str(tamper_up_depth)],
            expect_ok=False,
        )
        if rc == 0:
            all_ok = False

        # Tamper 2: Corrupted edge in upper cert (swap target child on node 0)
        tamper_up_edge = tmp / "tamper_upper_edge.strategy.cert"
        tamper_up_edge.write_text(src_up.replace("0A5B:1", "0A5B:2", 1), encoding="utf-8")
        rc, _, _ = run_one(
            "spec_tamper_upper_edge.log",
            ["verify-upper", str(tamper_up_edge)],
            expect_ok=False,
        )
        if rc == 0:
            all_ok = False

        # Tamper 3: Existing validation/tampered.strategy.cert
        rc, _, _ = run_one(
            "spec_tamper_validation_upper.log",
            ["verify-upper", str(RESULTS / "validation" / "tampered.strategy.cert")],
            expect_ok=False,
        )
        if rc == 0:
            all_ok = False

        # Tamper 4: Corrupted CAP in lower cert (claim DEPTH 6 for ab(5,5) via single CAP -> |S|=120 <= I_6)
        src_lo = (RESULTS / "ab_5_5" / "ab_5_5_lower_d5.refute.cert").read_text(encoding="utf-8")
        tamper_lo_cap = tmp / "tamper_lower_cap.refute.cert"
        tamper_lo_cap.write_text(
            src_lo.replace("DEPTH 5", "DEPTH 6", 1).replace("0 5 CAP", "0 6 CAP", 1),
            encoding="utf-8",
        )
        rc, _, _ = run_one(
            "spec_tamper_lower_cap.log",
            ["verify-lower", str(tamper_lo_cap)],
            expect_ok=False,
        )
        if rc == 0:
            all_ok = False

        # Tamper 5: Corrupted orbit coverage in ab_5_11_lower_d6 (drop last branch item & decrement K 36->35)
        src_lo11 = (RESULTS / "ab_5_11" / "ab_5_11_lower_d6.refute.cert").read_text(encoding="utf-8")
        lines11 = src_lo11.splitlines()
        toks = lines11[7].split(" ")
        assert toks[2] == "BRANCH" and toks[3] == "36"
        lines11[7] = " ".join(toks[:3] + ["35"] + toks[4:-1])
        tamper_lo_orbit = tmp / "tamper_lower_orbit.refute.cert"
        tamper_lo_orbit.write_text("\n".join(lines11) + "\n", encoding="utf-8")
        rc, _, _ = run_one(
            "spec_tamper_lower_orbit.log",
            ["verify-lower", str(tamper_lo_orbit)],
            expect_ok=False,
        )
        if rc == 0:
            all_ok = False

        # Tamper 6: Corrupted rem_depth mismatch in ab_5_11_lower_d6 (node 0 rem_depth 4 -> 5)
        lines11_d = src_lo11.splitlines()
        lines11_d[6] = "0 5 CAP"
        tamper_lo_depth = tmp / "tamper_lower_remdepth.refute.cert"
        tamper_lo_depth.write_text("\n".join(lines11_d) + "\n", encoding="utf-8")
        rc, _, _ = run_one(
            "spec_tamper_lower_remdepth.log",
            ["verify-lower", str(tamper_lo_depth)],
            expect_ok=False,
        )
        if rc == 0:
            all_ok = False

    print("\nALL_CHECKS_PASSED:", all_ok)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
