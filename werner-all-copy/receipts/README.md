# Verification receipts

| File | Origin and evidence |
| --- | --- |
| [comparator_d8_final_replay.txt](comparator_d8_final_replay.txt) | Stage 7 master output. Eleven Main A declarations were accepted in 628.52 s of isolated kernel replay. |
| [comparator_lean_d8.txt](comparator_lean_d8.txt) | Stage 7 eight-dimensional build and two final replays. Main A accepted 11 declarations in 648.42 s of isolated replay and the supplement accepted 3 in 439.41 s. Source paths in diagnostics were made release-relative. |
| [comparator_closure_master.txt](comparator_closure_master.txt) | Stage 7 master output. The seed, Main A to Main B implication and covariant no-go were accepted in 680.34 s of isolated replay. |
| [comparator_master.txt](comparator_master.txt) | Stage 7 six-declaration helper replay, including the A1 spectator identity. |
| [comparator-release-helpers.txt](comparator-release-helpers.txt) | Fresh release replay of the six helper declarations, with Windows exports and the isolated Linux kernel. |
| [break-d7-exact-replay.txt](break-d7-exact-replay.txt) and [data](break-d7-exact-replay.json) | Original low-dimensional rational checks and interval sign data. |
| [break-d7-a2-replay.txt](break-d7-a2-replay.txt) and [data](break-d7-a2-replay.json) | Original exact A2 block dimensions, generator checks and perturbation coefficients. |
| [appendix-ldl-generation.txt](appendix-ldl-generation.txt), [seven-witness-generation.txt](seven-witness-generation.txt), [qubit-recurrence-exact.txt](qubit-recurrence-exact.txt) | Original exact certificate generation and finite matrix checks. |
| [d8-multicopy-floating-point.txt](d8-multicopy-floating-point.txt) | Historical numerical regression of 12 double-precision complex effect tests. |
| [exact-cold-start.txt](exact-cold-start.txt) | Release replay of all rational certificates, including eight exact two- and three-copy filter checks. |
| [exact-linux.txt](exact-linux.txt) | The same rational checks via the Linux entry point after archive extraction. |
| [lean-cold-start.txt](lean-cold-start.txt) and [axioms.txt](axioms.txt) | Release source build, per-module timings and collected Lean axiom reports. |
| [paper-build.txt](paper-build.txt) | Two-pass preprint build and page, reference, font and layout checks. |

The two Main A timings come from different Stage 7 runs. The 14-declaration
Stage 7 count refers to Main A and its supplement. The master closure
checks its three named statements separately.
