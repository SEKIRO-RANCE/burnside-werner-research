# Trust-root semantics

The fixed declarations in [`lean/Challenge.lean`](lean/Challenge.lean) identify the matrices and quantifiers checked by the eight-dimensional proof. The second-edition manuscript gives the full table and derivation. [Semantic faithfulness section](paper/sections/verification.tex)

| Lean declarations | Matrix meaning |
| --- | --- |
| `swapMatrix`, `werner8Pair`, `rhoW8` | The swap $F_{ij,kl}=\delta_{il}\delta_{jk}$ and state $(23I-3F)/1448$. The flat representation uses the same entries after reindexing. |
| `IsState`, `transposeRight`, `IsNPT` | The state condition is positivity and trace one. Partial transpose replaces $\rho_{ij,kl}$ by $\rho_{il,kj}$. Negative partial transpose means a strictly negative quadratic expectation for some vector. |
| `Index`, `rhoCopies` | A word assigns a basis label at each copy position. Tensor-power matrix entries multiply site entries and collect the two parties' indices separately. |
| `krausBranch`, `separableOutput` | The output sums $(A_i\otimes B_i)\rho^{\otimes k}(A_i\otimes B_i)^*$ over arbitrary finite families of complex two-row local filters. |
| `bellNumerator`, `bellBound`, `MainA` | The Bell overlap numerator is bounded by $(1+\sqrt{2})/4$ times the output trace, for every positive copy count and every separable output of positive trace. |
| `splice`, `partialTrace`, `frobeniusSq` | The same summed local word is inserted in both matrix indices on the traced sites. The result uses the sum of squared entry magnitudes. |
| `qWord`, `wordIndex`, `Q_dk` | The partial-trace quadratic form on word coordinates is carried to flat indices by a bijection. |
| `IsUndistillable`, `MainB` | The form is nonnegative for every complex test matrix of rank at most two, for every positive copy count at the seed. Each party's test vector can span all its copies jointly. |
| `choiL`, `choiM`, `familyChoi`, `transposeInput` | The local map matrices are $aI-tF$ and $bI+cu_du_d^*$, with reordered product $J$. The input transpose sends $Q_{ia,jb}$ to $Q_{ja,ib}$. |
| `appendixJ`, `appendixQ`, `AppendixA` | The concrete seed satisfies the three positive matrix conditions and $(J-Q)S=0$ for the source map $S$. |
| `omega`, `LowerDimensionalNoGo` | A negative one-copy block witness excludes the specified covariant certificates in dimensions 2–7 under the stated local-map and output conditions. |
