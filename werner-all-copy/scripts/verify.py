"""Run the low-dimensional certificates, 8D spot checks and Lean source audit."""

import argparse
import subprocess
import sys
from time import perf_counter

from verify_lean import SCRIPTS, limited


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exact-only", action="store_true")
    args = parser.parse_args()
    if sys.version_info < (3, 10) or not __debug__:
        parser.error("Python 3.10 or later with assertions enabled is required")

    started = perf_counter()
    for script, extra, cap in (
        ("verify_break_d7.py", [], 14),
        ("verify_break_d7.py", ["--a2-only"], 2),
        ("verify_multicopy_d8.py", [], 14),
    ):
        command = limited([sys.executable, "-B", SCRIPTS / script, *extra], cap)
        result = subprocess.run(command, check=False)
        if result.returncode:
            raise SystemExit(result.returncode)
    print(f"EXACT_PASS exit=0 seconds={perf_counter() - started:.3f}", flush=True)

    if not args.exact_only:
        raise SystemExit(subprocess.run(
            [sys.executable, "-B", SCRIPTS / "verify_lean.py"], check=False
        ).returncode)


if __name__ == "__main__":
    main()
