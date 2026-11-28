import Stage7RankTwo
import Stage7BellAssembly

open Matrix
open scoped Kronecker BigOperators ComplexOrder

namespace WernerStage7

private def bobSwap {ι η : Type*} : ((ι × η) × (ι × η)) ≃ ((ι × η) × (ι × η)) where
  toFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  invFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Partial transpose commutes with local filtering after conjugating Bob's filter. -/
theorem transposeRight_local_filter {ι η : Type*} [Fintype ι] [Fintype η]
    (R : Square (ι × η)) (A : Matrix (Fin 2) ι ℂ) (B : Matrix (Fin 2) η ℂ) :
    transposeRight ((A ⊗ₖ B) * R * (A ⊗ₖ B)ᴴ) =
      (A ⊗ₖ B.map star) * transposeRight R * (A ⊗ₖ B.map star)ᴴ := by
  ext i j
  simp only [transposeRight, Matrix.mul_apply, Finset.sum_mul, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.map_apply, star_mul, star_star]
  let f (p : (ι × η) × (ι × η)) :=
    A i.1 p.2.1 * B j.2 p.2.2 * R p.2 p.1 * (star (B i.2 p.1.2) * star (A j.1 p.1.1))
  let g (p : (ι × η) × (ι × η)) :=
    A i.1 p.2.1 * star (B i.2 p.2.2) * R (p.2.1,p.1.2) (p.1.1,p.2.2) *
      (B j.2 p.1.2 * star (A j.1 p.1.1))
  calc
    _ = ∑ x, f x := (Fintype.sum_prod_type f).symm
    _ = ∑ x, g x := Fintype.sum_equiv bobSwap f g (by intro ⟨a,b⟩; dsimp [f,g,bobSwap]; ring)
    _ = _ := Fintype.sum_prod_type g

def singletVec (p : Qubit) : ℂ := (singletInt p : ℂ)

private theorem singlet_as_trace (R : Square Qubit) :
    (star singletVec ⬝ᵥ ((transposeRight R).mulVec singletVec)).re =
      R.trace.re - 2 * bellNumerator R := by
  simp [singletVec, singletInt, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, transposeRight, bellNumerator]
  ring

theorem local_filter_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Square ι) (V : Matrix κ ι ℂ) (s : κ → ℂ) :
    star s ⬝ᵥ ((V * M * Vᴴ).mulVec s) =
      star (Vᴴ.mulVec s) ⬝ᵥ (M.mulVec (Vᴴ.mulVec s)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  ext i
  simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul, star_star]

private def alphaFilter {ι : Type*} (u : Fin 2 → ι → ℂ) : Matrix (Fin 2) ι ℂ := fun i j => star (u i j)

private def betaFilter {ι : Type*} (v : Fin 2 → ι → ℂ) : Matrix (Fin 2) ι ℂ :=
  fun i j => if i = 0 then -v 1 j else v 0 j

private theorem adjoint_singlet {ι : Type*} (u v : Fin 2 → ι → ℂ) (x : ι × ι) :
    ((alphaFilter u ⊗ₖ (betaFilter v).map star)ᴴ.mulVec singletVec) x =
      u 0 x.1 * v 0 x.2 + u 1 x.1 * v 1 x.2 := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, alphaFilter, betaFilter, singletVec, singletInt]

theorem seed_from_negative_rank_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Square (ι × ι)) (hR : R.PosSemidef) (X : Square ι) (hr : X.rank ≤ 2)
    (hn : let ψ : ι × ι → ℂ := fun x => X x.1 x.2
      (star ψ ⬝ᵥ ((transposeRight R).mulVec ψ)).re < 0) :
    ∃ A B : Matrix (Fin 2) ι ℂ,
      let T := (A ⊗ₖ B) * R * (A ⊗ₖ B)ᴴ
      0 < T.trace.re ∧ T.trace.re/2 < bellNumerator T := by
  obtain ⟨u,v,hx⟩ := WernerStage7RankTwo.factor_rank_two X hr
  let A := alphaFilter u
  let B := betaFilter v
  let T := (A ⊗ₖ B) * R * (A ⊗ₖ B)ᴴ
  have hT : T.PosSemidef := hR.mul_mul_conjTranspose_same _
  have he : ((A ⊗ₖ B.map star)ᴴ.mulVec singletVec) = (fun x : ι × ι => X x.1 x.2) :=
    funext fun x => (adjoint_singlet u v x).trans (hx x.1 x.2).symm
  have hsinglet : T.trace.re - 2*bellNumerator T < 0 := by
    rw [← singlet_as_trace]
    change (star singletVec ⬝ᵥ ((transposeRight ((A ⊗ₖ B) * R * (A ⊗ₖ B)ᴴ)).mulVec singletVec)).re < 0
    rwa [transposeRight_local_filter, local_filter_quadratic, he]
  have ht : 0 < T.trace.re := by
    have htrace : 0 ≤ T.trace := Finset.sum_nonneg (fun i _ => hT.diag_nonneg)
    by_contra! ht
    have hre : T.trace.re = 0 := le_antisymm ht (Complex.nonneg_iff.mp htrace).1
    have him : T.trace.im = 0 := (Complex.nonneg_iff.mp htrace).2.symm
    have hzero : T.trace = 0 := Complex.ext (by simpa using hre) (by simpa using him)
    have hz := hT.trace_eq_zero_iff.mp hzero
    simp [hz, bellNumerator] at hsinglet
  exact ⟨A, B, ht, by linarith⟩

end WernerStage7
