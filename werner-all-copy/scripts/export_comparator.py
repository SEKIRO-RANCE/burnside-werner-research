"""Export a built challenge and solution for isolated Comparator replay."""

import argparse
import json
import shutil
import subprocess
from time import perf_counter

from verify_lean import BUILD, LEAN, limited

PRIMITIVES = """
Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div
Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
optParam autoParam semiOutParam outParam
""".split()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=("main-a", "supplement", "closure", "helpers"))
    args = parser.parse_args()
    started = perf_counter()
    config_path = LEAN / "comparator" / f"{args.suite}.json"
    config = json.loads(config_path.read_text(encoding="utf-8-sig"))
    modules = config["challenge_module"], config["solution_module"]
    if any(not (LEAN / BUILD / f"{module}.olean").is_file() for module in modules):
        parser.error("Build the release with verify.ps1 or verify.sh before exporting.")
    destination = LEAN / ".lake" / "comparator" / args.suite
    destination.mkdir(parents=True, exist_ok=True)
    roots = PRIMITIVES + config["permitted_axioms"] + config["theorem_names"]
    for role, module in zip(("challenge", "solution"), modules, strict=True):
        print(f"EXPORTING {module}", flush=True)
        with (destination / f"{role}.ndjson").open("wb") as stream:
            result = subprocess.run(
                limited(["lake", "env", "leanexport", module, "--", *roots]),
                cwd=LEAN, stdout=stream, check=False,
            )
        if result.returncode:
            raise SystemExit(result.returncode)
    shutil.copyfile(config_path, destination / "comparator.json")
    print(f"COMPARATOR_EXPORT_PASS suite={args.suite} seconds={perf_counter() - started:.3f}")


if __name__ == "__main__":
    main()
