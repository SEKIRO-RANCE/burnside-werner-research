# All-copy 8D Werner bound entanglement and low-dimensional obstructions

Islam Faisal proved that the Werner state
$\rho_W(8,-3/23)=(23I-3F)/1448$ on $\mathbb C^8\otimes\mathbb C^8$ has negative
partial transpose (NPT) and is bound entangled. Here $I$ is the identity and
$F$ swaps the two local registers. This release gives, to our knowledge, the
first end-to-end unconditional Lean 4 formalization of that proof checked by
Comparator, a tool for replaying declarations in an isolated Lean kernel.
The new mathematical results concern specified local-map certificates in
dimensions 2–7. Faisal's revised proof covers every local dimension $d\ge3$.
[Faisal's original proof](https://arxiv.org/abs/2611.34921v1)
· [Revised proof](https://arxiv.org/abs/2611.34921v2)

The [16-page second edition](paper/main.pdf) presents the exact covariant frontier and its limiting proof. See the [arXiv sources](../arxiv/werner-all-copy-source.tar.gz), [covariant certificate supplement](artifact/covariant-certificates.zip), and [trust-root semantics](TRUST_ROOT.md).

## Results at a glance

| Result | Statement and scope | Evidence |
| --- | --- | --- |
| 8D state and **Main A** (Faisal) | The state is positive with trace one. Its partial transpose has eigenvalue $-1/1448$. For every positive copy count and every finite sum of product Kraus branches with positive output trace, normalized two-qubit Bell fidelity is at most $(1+\sqrt{2})/4$. | [`WernerStage7.werner_bell_all_copies`](lean/WernerCoherence.lean) and [11 audited declarations](lean/comparator/main-a.json) |
| **Main B** and the bridge (formalization of Faisal's conclusion) | For every positive copy count, the partial-trace form $Q_{8,k}(-3/23;X)$ is nonnegative for every complex matrix $X$ of rank at most two. A hypothetical negative value yields a positive-trace seed with fidelity above $1/2$. Repeated purification would cross the Main A ceiling in finitely many rounds. | [Seed and implication](lean/Stage7ClosureSolution.lean) · [Unconditional Main B](lean/Stage7Purification.lean) · [Supplementary replay](lean/comparator/supplement.json) |
| **Original covariant no-go**, $2\le d\le7$ (new) | For completely positive local maps $L=a\Delta-tT$, $M=b\Delta+c\,\mathrm{id}$, an NPT output on the maximally correlated input forces a strictly negative one-copy block quadratic form. $\Delta(X)=\operatorname{Tr}(X)I$ and $T(X)=X^T$. The theorem covers all real coefficients in the completely positive region, including $b=0$. | [`WernerStage7Master.two_to_seven_no_go`](lean/Stage7ClosureSolution.lean) · [Isolated replay](receipts/comparator_closure_master.txt) |
| **A1**, unaveraged two-copy tensor family, $2\le d\le7$ (new) | A positive multiple of $\rho_W(d,\alpha)^{\otimes2}$ with $-1\le\alpha<-1/d$ is excluded for the full four-term local tensor spans. Compression of the second output gives the one-copy obstruction. | [Lean spectator-factor identity](lean/Stage7A1.lean) · [Mathematical reduction and rational replay](paper/sections/extensions.tex) |
| **A2 and B2 extensions** (new) | The two-copy A2 paired input transforms and specified copy-swap perturbations, and the specified one-copy B2 noncovariant perturbations, admit explicit negative witnesses. The non-paired perturbation intervals cover $d=3,\dots,7$ and $-1/2\le\alpha<-1/d$ under the displayed perturbation caps. | [Exact rational Python certificates](scripts/verify_break_d7.py) · [Family definitions and caps](paper/sections/extensions.tex) |

A Kraus branch is a matrix action of the form $R\mapsto KRK^*$, with
$K=A\otimes B$ for a product branch. Bell fidelity is the overlap with
$(|00\rangle+|11\rangle)/\sqrt{2}$ after normalization. A map is completely
positive if adjoining an identity map on any finite auxiliary system
preserves positive semidefiniteness. The dimensional obstruction applies to
the stated map families and their block-positivity certificate.

## Statements, proof and trust root

[`lean/Challenge.lean`](lean/Challenge.lean) fixes the exact state, register
order, Choi matrices (matrix representations of linear maps), the four
Appendix A conditions, `MainA`, `MainB`, and `LowerDimensionalNoGo`. The
`Expected` modules assemble the declaration types from those definitions.
The corresponding `Solution` modules provide the proofs. Two small
dependency modules reuse the earlier partial-trace identity with a local
module name. The all-copy conclusions are derived from the explicit
eight-dimensional certificate.

Faisal's Lemmas 1–4 give the state, local map image, certificate and
arbitrary-copy block positivity. Lean checks the three $4096\times4096$
positive-semidefinite conditions on 15 integer-scaled representative
blocks of orders $22,42,1,3,6$ and checks the anchoring identity by
exact contraction.
For Lemmas 5–6, Lean proves the scalar coherence bound for every product
Kraus branch using complementary effect transforms and tensor
amplification, then sums the branches. This covers the rank-one instances
needed by the theorem. Faisal's Appendix B gives the corresponding
trace-norm argument for general effects. The formal bridge to Main B checks the
rank-two filter, the finite Bell twirl and the purification recurrence.
We thank Islam Faisal for making the construction and certificate explicit.
[Version 1 of the preprint](https://arxiv.org/html/2611.34921v1)

## Axiom and isolation audit

The checked core declarations depend on precisely `propext` (propositional
extensionality), `Classical.choice` (classical choice), and `Quot.sound`
(soundness of quotient identifications). The proof sources contain zero
`sorry` placeholders. The original Main A and supplement runs passed 11
and 3 declarations, respectively. The separately reported master closure
replays the named seed, implication and no-go declarations. A further
six-declaration helper replay includes the A1 spectator identity. The full
A1 family reduction and the A2/B2 interval exclusions use the paper argument
and exact rational Python recomputation. Lean also checks an
[identity-factor obstruction](lean/Stage7IdentityFactor.lean) and
[the counterexample outside the completely positive region](lean/NoGoWithoutCP.lean).
[Historical and cold-start receipts](receipts/README.md)

## Reproduce

Use Git, Elan (the Lean toolchain manager), and Python 3.10 or later with
assertions enabled. The [toolchain](lean/lean-toolchain) and
[Lake manifest](lean/lake-manifest.json) pin Lean 4.36.0 and Mathlib, Lean's
mathematics library. Initialize the pinned dependency cache once with
`lake exe cache get` from `lean/`. An existing cache for the same
revisions can be placed in `lean/.lake/packages/` instead.

From the repository root on Windows with a Python environment active:

```powershell
pwsh -NoProfile -File ./scripts/verify.ps1
```

On Linux with `prlimit` from util-linux installed:

```bash
bash scripts/verify.sh
```

Both commands run the rational certificates and compile the release sources
serially, then check the axiom reports. They accept `--exact-only` for the
rational checks alone. The Windows Job Object limits the process tree's
committed memory to 14 GiB and sets affinity to one available logical
processor. The A2 command has a 2 GiB limit. Linux applies the corresponding
address-space limits. Lean uses one worker thread and a 32 MiB thread stack.
The Python checks use only the standard library.

### Isolated Comparator replay

After the source build, export any suite from the repository root, using
`python` on Windows or `python3` on Linux. Run the second command on Linux
or from Windows Subsystem for Linux with the same Lean toolchain,
`bubblewrap` (the sandbox utility), `prlimit`, and GNU `time`. The host
must permit the user and network namespaces required by `bubblewrap`.

```bash
python3 -B scripts/export_comparator.py main-a
bash scripts/replay_comparator.sh main-a
```

The suite names are `main-a`, `supplement`, `closure`, and `helpers`.
For a Windows export, run the Linux command in the mounted checkout.
The replay reads the exports from an isolated, read-only filesystem with
an empty network namespace. [Comparator configurations](lean/comparator/)

### Preprint and file integrity

Compile from `paper/` with two runs of
`pdflatex -interaction=nonstopmode -halt-on-error main.tex`. The preprint
uses the arXiv quantum-physics category (`quant-ph`). Check the shipped
files against [SHA256SUMS.txt](SHA256SUMS.txt), the SHA-256 file-digest list.
On Linux use `sha256sum --check SHA256SUMS.txt` from this directory.

## Repository layout

| Path | Contents |
| --- | --- |
| [`lean/`](lean/) | Trust root, proof modules, axiom entry point `ReleaseAudit.lean`, Lake configuration and Comparator suites |
| [`scripts/`](scripts/) | Portable verification, exact witness data, rational checks and isolation replay |
| [`receipts/`](receipts/) | Historical Comparator and arithmetic outputs plus release cold-start receipts |
| [`paper/`](paper/) | Second-edition manuscript, LaTeX source and compiled PDF |
| [`artifact/`](artifact/) | Exact covariant certificates, checking scripts and archived evidence |
| [`TRUST_ROOT.md`](TRUST_ROOT.md) | Crosswalk between formal declarations and physical matrix operations |
| [`CITATION.cff`](CITATION.cff) | Citation File Format metadata for the software |
| [`LICENSE`](LICENSE) and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) | MIT license and dependency attribution |

