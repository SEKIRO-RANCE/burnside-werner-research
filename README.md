# Burnside groups and Werner states

Research papers and verification materials by Xinchen Yang.

| Work | Paper or report | Verification materials |
| --- | --- | --- |
| A. Machine-Checked Orders of Classical Free Burnside Groups in Lean 4 | [Paper](burnside/paper/main.pdf) · [Source](burnside/paper/main.tex) | [Verification archive](burnside/artifact/burnside-verification.zip) · [Replay instructions](burnside/artifact/ARTIFACT_README.md) |
| B. Separable Compression Bounds for Finite-Copy Werner Undistillability | [Paper](werner-finite-copy/paper/main.pdf) · [Source](werner-finite-copy/paper/main.tex) | [Verification archive](werner-finite-copy/artifact/werner_stage5_release.zip) |
| C. Machine-Checked Formalization of All-Copy 8D NPT Bound Entanglement and Exact No-Go Obstructions for Dimensions 2–7 | [Paper](werner-all-copy/paper/main.pdf) · [Source](werner-all-copy/paper/main.tex) | [Proofs, scope, and replay instructions](werner-all-copy/README.md) |
| D. Stage 12 report on Werner states | [Full report in Chinese](werner-stage12/stage12/master/reports/stage12_report.md) | [Proof files, certificates, and cited replay outputs](werner-stage12/) |

A formalizes finite cases of the Burnside problem in Lean 4, a proof assistant. B gives finite-copy bounds for Werner states, a family of bipartite quantum states, and records the low-copy hypotheses for the transfer results. C formalizes Islam Faisal's eight-dimensional bound-entanglement proof and derives obstructions for specified local maps in lower dimensions. NPT denotes negative partial transpose. [Faisal's original paper](https://arxiv.org/abs/2611.34921v1)

## Paper sources

The [arXiv source archives](arxiv/) are self-contained. Extract one archive and build its main.tex with latexmk. A and C use PDFLaTeX. B uses XeLaTeX and includes its compiled bibliography. Each archive contains the complete paper. The separate verification archives preserve the supporting materials from the research projects.
