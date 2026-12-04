# Burnside verification artifact

The artifact accompanies *Machine-Checked Orders of Classical Free Burnside Groups in Lean 4*. Lean is the proof assistant and Mathlib is its mathematical library. The project pins Lean and Mathlib to `v4.36.0`. Extract `burnside-verification.zip` for the standalone source and evidence bundle. Use its `burnside-verification` directory as the repository root in the commands below. The same entry points accept the absolute path to a prepared checkout.

## Prepare a fresh checkout once

Install the Lean toolchain manager elan, Git, and a C++20 compiler named `g++`. On Windows use PowerShell 7 and a native MinGW-w64 toolchain. On Linux use Bash, GNU coreutils, GNU time, and a running per-user systemd manager with its cgroup v2 memory controller available for the full audit. From the checkout's `lean_proofs` directory, run the documented Lean preparation.

~~~text
lake exe cache get
lake build
~~~

This preparation may fetch the pinned dependencies and compile the proof modules. The verification command below uses the prepared project. Its runtime, memory limits and read-only guarantees apply to verification. On a different operating system, prepare that system's native Lean environment before verifying. The files needed to prepare it are `lean_proofs/lean-toolchain`, `lean_proofs/lakefile.toml`, `lean_proofs/lake-manifest.json`, `lean_proofs/Burnside.lean` and the project sources imported from that entry point.

## Verify from any working directory

On Windows, start from the unpacked `burnside-verification` directory. Use logical processor 24 if the machine exposes it.

~~~powershell
pwsh -NoProfile -File ./paper_workspace/paper2_lean_burnside/artifact/verify_artifact.ps1 -RepositoryRoot $PWD.Path -LeanProcessor 24
~~~

Linux, using the path to the prepared native checkout.

~~~bash
bash /path/to/checkout/paper_workspace/paper2_lean_burnside/artifact/verify_artifact.sh /path/to/checkout
~~~

Omit `-LeanProcessor` for the system's current processor set. Successful verification exits zero after comparing the historical receipts, replaying the finite-model programs in `src/round18_light_falsifier.cpp` and `src/round19_wright_falsifier.cpp`, and running the configured axiom audit. The Wright replay includes its small characteristic-two calculation. Each deterministic output is compared with its published receipt after removing recorded resource rows. For the audit the verifier imports `Burnside.WrightBoundFourComplete` and reuses the original `lean_proofs/Audit.lean` in a disposable file. The optional `-CppOnly` on Windows or second argument `--cpp-only` on Linux selects receipt comparison and the C++ portion.

Each platform bounds the C++ compile and replay below 180 seconds and one gibibyte (GiB, 2^30 bytes). Windows limits process-tree commit for the C++ stages (memory requiring backing storage), and Linux limits their virtual address space. Lake resolves the pinned project environment and exits before the verifier starts Lean directly. The Lean audit uses one worker thread, a 32-mebibyte stack, and Lean's own allocation limit. Windows enforces a hard working-set limit of 2,147,483,647 bytes on Lean. Linux separately measures peak resident set size (RSS), meaning pages resident in physical memory. The verifier writes only to a disposable temporary directory.

### Windows measurements from the extracted artifact

| Stage | Wall time | Peak resident memory | Peak commit |
| --- | ---: | ---: | ---: |
| Lean audit, 2,837 library theorems | 22.199 s | 1,855,373,312 bytes (1.73 GiB) | 4,249,366,528 bytes (3.96 GiB) |
| Light C++ check | 0.045 s | 5,746,688 bytes | 2,797,568 bytes |
| Wright finite-model and symbolic check | 0.078 s | 7,135,232 bytes | 4,497,408 bytes |

The 2 GiB Lean budget applies to resident memory. The Windows job reports commitment separately. The Linux Lean stage runs in a transient user control group (cgroup) with a 2,147,479,552-byte hard memory limit and swap disabled. The limit covers memory charged to the cgroup, including its charged file-cache pages. GNU time separately measures the Lean process's peak RSS, which can include shared pages charged elsewhere. The script rejects a reported RSS of 2 GiB or above. The Linux receipt records dependency preparation, source build, and final audit separately, with elapsed seconds and peak RSS in kibibytes (KiB, 2^10 bytes).

### Native Linux measurements from the extracted artifact

The Ubuntu x86-64 environment under WSL 2 ran the native Lean release. Dependency preparation decompressed 9,117 cache entries in 299.34 seconds. The isolated source-build continuation completed all 6,254 jobs in 111.99 seconds. Source compilation used serial module preparation with a 64 MiB compiler thread stack following failures during the initial build. An individual source compiler reached 2,239,584 KiB of peak RSS. This is a separate preparation measurement.

| Verification stage | Wall time | Peak resident memory |
| --- | ---: | ---: |
| Lean audit, 2,837 library theorems | 12.43 s | 1,544,148 KiB (1.47 GiB) |
| Light C++ check | 0.02 s | 3,900 KiB |
| Wright finite-model and symbolic check | 0.06 s | 4,820 KiB |

The Linux audit loads private declarations from each of the 40 project modules explicitly, with the usual import visibility for their dependencies. The same audit checks the full set of project declarations and their transitive dependencies. The theorem records agree with the Windows run, including repeated displayed names. [Windows receipt](receipts/windows-replay.txt) · [Linux receipt](receipts/linux-replay.txt)

## Interpret the evidence

- The archive's `theorem-map.tsv` lists the PDF theorem number and label, the qualified Lean declaration, the repository path, and the declaration's one-based line. Entries for Theorem 9 include its actual arithmetic hypotheses.
- The archive's `archive-receipts.tsv` gives each Windows file, Linux file, and exact required record as tab-separated columns. The verifier compares each pair after removing carriage returns and checks that the given record occurs. The exponent-five normal-generator inventory and periodic replay are checked from their original archived records.
- The axiom audit examines all local theorem, definition, and opaque constants loaded by the complete project entry point. Its permitted transitive dependencies are propositional extensionality (`propext`), classical choice (`Classical.choice`), and quotient soundness (`Quot.sound`).
- The archive check verifies recorded data and their provenance. It does not execute the historical characteristic-31 scan or the frozen exponent-seven and exponent-eight scans. The canceled class-20 and degree-21 tasks have no invocation in this artifact.
- The two scripts in the extracted verification archive are the verification entry points for the manuscript.
