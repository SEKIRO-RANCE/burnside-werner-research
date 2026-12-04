# Burnside groups and Werner states

Research papers, formal proofs, and exact certificates by **Xinchen Yang**.

## Papers and artifacts

| Paper | Manuscript | Source and verification |
| --- | --- | --- |
| *Machine-Checked Orders of Classical Free Burnside Groups in Lean 4* | [17-page paper](burnside/paper/main.pdf) | [LaTeX](burnside/paper/main.tex) · [arXiv source](arxiv/burnside-source.tar.gz) · [verification archive](burnside/artifact/burnside-verification.zip) · [replay instructions](burnside/artifact/ARTIFACT_README.md) |
| *Separable Compression Bounds for Finite-Copy Werner Undistillability* | [16-page paper](werner-finite-copy/paper/main.pdf) | [LaTeX](werner-finite-copy/paper/main.tex) · [arXiv source](arxiv/werner-finite-copy-source.zip) · [sealed Stage 5 archive](werner-finite-copy/artifact/werner_stage5_release.zip) |
| *All-Copy Undistillability of Werner States above Dimension Seven and the Exact Covariant Frontier* | [16-page edition 2](werner-all-copy/paper/main.pdf) | [LaTeX](werner-all-copy/paper/main.tex) · [arXiv source](arxiv/werner-all-copy-source.tar.gz) · [covariant certificates](werner-all-copy/artifact/covariant-certificates.zip) · [trust-root semantics](werner-all-copy/TRUST_ROOT.md) |

## Results and verification

Lean 4 checks formal proofs. Three-way replay means Comparator (statement and assumption matching with kernel replay), the standalone default Lean kernel, and Nanoda (an independent Lean kernel implementation). Werner states are bipartite states built from identity and swap operators. NPT means negative partial transpose, and PPT means positive partial transpose.

| Result | Evidence |
| --- | --- |
| **Classical Burnside groups.** Finiteness for every finite rank at all five classical finite exponents $n\in\{1,2,3,4,6\}$. | **Lean 4.** The paper artifact audits 2,837 theorems in 22.199 s on [Windows](burnside/artifact/receipts/windows-replay.txt) and 12.43 s on [Linux](burnside/artifact/receipts/linux-replay.txt). Follow-up rounds 22–24 brought the later library audit to [3,716 theorems](burnside/artifact/receipts/round-024-audit.txt). |
| **Independent eight-dimensional all-copy formalization and dimension lifting.** | **Lean 4 and Comparator** for [Faisal's original seed](werner-all-copy/receipts/comparator_closure_master.txt) and [its dimension lifting](werner-all-copy/receipts/d8-dimension-lift-comparator.txt). **Three-way replay** for the [rectangular-seed lift to every $d\ge8$ given the eight-dimensional fidelity bound](werner-stage13-22/stage13/master/outputs/rectangular_strict_target_lean_audit.txt) and the [29-dimensional seed and interval](werner-stage13-22/stage13/complete_cov/outputs/seed29_three_kernels.txt). |
| **Four-parameter covariant family.** Impossibility in dimensions 2–7, a unique peak of swap penetration over integer dimensions at $d^*=29$, an irreducible sextic for $c^*$, and irreducible degree-seven optimal endpoints at dimensions 8 and 29. | **Lean 4 and Comparator** for the [2–7 obstruction](werner-all-copy/receipts/comparator_closure_master.txt). **Three-way replay** for the [peak and endpoints](werner-stage13-22/stage13/master/reports/stage13_report.md) and the [complete formal limit, expressed by `Tendsto`](werner-stage13-22/stage14/master/reports/stage14_report.md). |
| **Independent two-input rectangular product certificates.** Dimensions 5–8, swap penetration $r>0.0711$ at dimension 20, and a width-$1.66\times10^{-8}$ rational bracket for the six-site asymptotic constant $c_6^*$. | **Exact rational checks** in [Stages 13–22](werner-stage13-22/README.md). **Native Lean 4** accepted [`npt_bound_entanglement_d5_historical_uncond`](werner-stage13-22/stage22/d5_triple/lean/Challenge.lean). Its slimmer full export was counted at 188.66 MB. Offline three-way replay remains open after [the upper-cone replay failed](werner-stage13-22/stage22/d5_triple/outputs/batch_A_projection_linux_02.txt). |
| **Pure sources of Schmidt rank at most two.** The rank counts the minimum number of product terms. Under the certificate hypotheses, the output is PPT. | **Three-way replay.** [Stage 21 receipt](werner-stage13-22/stage21/triple_close/outputs/rank_two_replay_02.txt). |
| **Closed-form finite-copy bound.** For $d\ge3$ and $k\ge4$, the same-dimension three-copy endpoint at $\alpha=-1/2$ implies $k$-copy undistillability at $\alpha\ge-k/[d(k-3)+6]$. | **Lean 4 and Comparator.** [Statement and hypotheses](werner-finite-copy/paper/main.pdf) · [Stage 5 replay package](werner-finite-copy/artifact/werner_stage5_release.zip). |

## Priority and scope

We credit **Islam Faisal** with solving the existence of NPT bound entanglement. His first preprint proved existence in dimension 8, and the revised proof covers every local dimension $d\ge3$. The Werner results above give the scope of this project's independent formalization and additional mathematical contributions. [Faisal, arXiv:2611.34921v2](https://arxiv.org/abs/2611.34921v2)

The [Stage 12 archive](werner-stage12/) and [Stage 13–22 archive](werner-stage13-22/README.md) contain dated reports, proof sources, and receipts. See [citation metadata](CITATION.cff), the [MIT license](LICENSE), and the [SHA-256 file checksums](SHA256SUMS.txt).

## AI assistance

The author used AI tools for proof exploration and formalization. Xinchen Yang takes responsibility for the definitions, mathematical reasoning, and machine verification.
