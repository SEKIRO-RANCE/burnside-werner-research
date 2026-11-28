"""Build the release modules serially and check the printed Lean axiom sets."""

import os
import re
import subprocess
import sys
from graphlib import TopologicalSorter
from pathlib import Path
from time import perf_counter

SCRIPTS = Path(__file__).resolve().parent
LEAN = SCRIPTS.parent / "lean"
BUILD = Path(".lake/build/lib/lean")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "WernerStage7.werner_bell_all_copies",
    "WernerStage7.werner_Q_all_copies",
    "WernerStage7.mainA_implies_mainB",
    "WernerStage7.lower_dimensional_no_go",
    "WernerStage7Master.negative_q_to_seed",
    "WernerStage7Master.fidelity_bound_implies_undistillability",
    "WernerStage7Master.two_to_seven_no_go",
    *("WernerStage7Audit." + name for name in (
        "npt_state", "appendix_a", "exact_annihilation", "choi_sandwich",
        "image_all_copies", "restricted_block_all_copies", "copies_psd",
        "scalar_block_cauchy_schwarz", "product_filter_population_split",
        "branch_coherence_all_copies", "main_a",
    )),
    *("WernerStage7SupplementAudit." + name for name in (
        "main_a_implies_main_b", "main_b", "lower_no_go",
    )),
}


def limited(command, gib=14):
    if os.name == "nt":
        return [sys.executable, "-B", SCRIPTS / "limit_job.py", "--gib", str(gib), "--", *command]
    return ["prlimit", f"--as={gib * 2**30}", "--", *command]


def main():
    started = perf_counter()
    modules = {}
    for source in sorted(LEAN.glob("*.lean")):
        code = source.read_text(encoding="utf-8-sig")
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
            raise SystemExit(f"Unchecked declaration or tactic in {source.name}")
        modules[source.stem] = re.findall(r"^import\s+(\S+)", code, re.MULTILINE)
    order = TopologicalSorter({
        module: [dep for dep in imports if dep in modules]
        for module, imports in modules.items()
    }).static_order()

    version = subprocess.check_output(["lean", "--version"], cwd=LEAN, text=True).strip()
    if not version.startswith("Lean (version 4.36.0,"):
        raise SystemExit(f"Expected Lean 4.36.0, found {version}")
    print(version, flush=True)
    path = subprocess.check_output(
        ["lake", "env", sys.executable, "-X", "utf8", "-B", "-c",
         "import os; print(os.environ['LEAN_PATH'])"],
        cwd=LEAN, encoding="utf-8",
    ).strip().splitlines()[-1]
    environment = dict(os.environ, LEAN_PATH=os.pathsep.join((str(BUILD), path)))
    (LEAN / BUILD).mkdir(parents=True, exist_ok=True)
    seen = set()
    for module in order:
        module_started = perf_counter()
        print(f"COMPILING {module}", flush=True)
        command = ["lean", "--threads=1", "--tstack=32768",
                   "-o", BUILD / f"{module}.olean", f"{module}.lean"]
        result = subprocess.run(limited(command), cwd=LEAN, env=environment,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
        sys.stdout.buffer.write(result.stdout)
        sys.stdout.buffer.flush()
        if result.returncode:
            raise SystemExit(result.returncode)
        output = result.stdout.decode("utf-8", errors="replace")
        if "sorryAx" in output or "uses 'sorry'" in output:
            raise SystemExit(f"Placeholder proof in {module}")
        for name, axiom_list in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", output, re.MULTILINE):
            axioms = set(axiom_list.split(", ")) if axiom_list else set()
            if not axioms <= STANDARD or name in REQUIRED and axioms != STANDARD:
                raise SystemExit(f"Unexpected axiom set for {name}: {axiom_list}")
            seen.add(name)
        print(f"LEAN_MODULE_PASS {module} seconds={perf_counter() - module_started:.3f}", flush=True)
    if missing := REQUIRED - seen:
        raise SystemExit(f"Missing axiom reports: {', '.join(sorted(missing))}")
    print(f"LEAN_PASS exit=0 modules={len(modules)} audited={len(seen)} "
          f"required={len(REQUIRED)} seconds={perf_counter() - started:.3f}", flush=True)


if __name__ == "__main__":
    main()
