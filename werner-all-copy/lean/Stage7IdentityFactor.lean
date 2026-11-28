import BlockCoherence

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

variable {ι η : Type} [Fintype ι] [Fintype η] [DecidableEq ι]

def identityFactorChoi (J : Square (η × η)) : Square ((ι × η) × (ι × η)) :=
  fun p q => delta p.1.1 p.2.1 * delta q.1.1 q.2.1 * J (p.1.2,p.2.2) (q.1.2,q.2.2)

theorem identityFactor_entry (J : Square (η × η)) (X : Square (ι × η)) (p q : ι × η) :
    choiAction (identityFactorChoi J) X p q =
      ∑ a : η, ∑ b : η, J (a,p.2) (b,q.2) * X (p.1,a) (q.1,b) := by
  change (∑ a : ι × η, ∑ b : ι × η,
    (delta a.1 p.1 * delta b.1 q.1) * J (a.2,p.2) (b.2,q.2) * X a b) = _
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ i : ι, delta i p.1 * (∑ a : η, ∑ j : ι, delta j q.1 *
          (∑ b : η, J (a,p.2) (b,q.2) * X (i,a) (j,b))) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    _ = _ := by simp [delta, ite_mul]

private theorem coordinate_sesq {γ : Type} [Fintype γ] [DecidableEq γ]
    (X : Square γ) (p q : γ) : sesq X (fun i => delta i p) (fun i => delta i q) = X p q := by
  simp only [sesq, dotProduct, mulVec, Pi.star_apply, delta, apply_ite star, star_one, star_zero,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Identity on the first subsystem exposes an output entry joining different first coordinates. -/
theorem identity_factor_block_failure [DecidableEq η] (J : Square (η × η)) (u : ι × η → ℂ)
    (p q : ι × η) (hpq : p.1 ≠ q.1)
    (hσ : choiAction (identityFactorChoi J) (outer u u) p q ≠ 0) :
    ∃ v : ι × η → ℂ, let C := choiAction (identityFactorChoi J)
      let w := u-v
      ¬ (fromBlocks (C (outer w w)) (C (outer v w)) (C (outer w v))
        (C (outer v v))).PosSemidef := by
  let C := choiAction (identityFactorChoi J (ι := ι))
  let v (i : ι × η) := if i.1 = p.1 then u i else 0
  let w := u-v
  have hwp (i : η) : w (p.1,i) = 0 := by simp [w,v,Pi.sub_apply]
  have hvq (i : η) : v (q.1,i) = 0 := by simp [v,Ne.symm hpq]
  have hvp (i : η) : v (p.1,i) = u (p.1,i) := by simp [v]
  have hwq (i : η) : w (q.1,i) = u (q.1,i) := by simp [w,Pi.sub_apply,hvq]
  have h₀ : C (outer w w) p p = 0 := by
    simp only [C, identityFactor_entry, outer, vecMulVec_apply, Pi.star_apply, hwp, mul_zero,
      zero_mul, Finset.sum_const_zero]
  have h₁ : C (outer v v) q q = 0 := by
    simp only [C, identityFactor_entry, outer, vecMulVec_apply, Pi.star_apply, hvq, mul_zero,
      zero_mul, Finset.sum_const_zero]
  have h₀₁ : C (outer v w) p q = C (outer u u) p q := by
    simp only [C, identityFactor_entry, outer, vecMulVec_apply, Pi.star_apply, hvp, hwq]
  refine ⟨v, ?_⟩
  change ¬ (fromBlocks (C (outer w w)) (C (outer v w)) (C (outer w v)) (C (outer v v))).PosSemidef
  intro h
  have hs := block_scalar_coherence _ _ _ _ h (fun i => delta i p) (fun i => delta i q)
  simp only [coordinate_sesq, h₀, h₁, h₀₁, Complex.zero_re, zero_mul, Real.sqrt_zero] at hs
  exact hσ (norm_le_zero_iff.mp hs)

/-- A nonzero diagonal entry of the other local Choi matrix gives a two-coordinate obstruction. -/
theorem identity_factor_diagonal_failure (J : Square (ι × ι)) (i j b : ι) (hij : i ≠ j)
    (hJ : J (j,b) (j,b) ≠ 0) :
    let C := choiAction (identityFactorChoi J (ι := ι))
    let u (p : ι × ι) : ℂ := delta p.1 p.2
    ∃ v : ι × ι → ℂ, let w := u-v
      ¬ (fromBlocks (C (outer w w)) (C (outer v w)) (C (outer w v))
        (C (outer v v))).PosSemidef := by
  let C := choiAction (identityFactorChoi J (ι := ι))
  let u (p : ι × ι) : ℂ := delta p.1 p.2
  let v (p : ι × ι) : ℂ := delta p (i,j)
  let w := u-v
  have hvi (a : ι) : v (i,a) = delta a j := by simp [v,delta]
  have hvj (a : ι) : v (j,a) = 0 := by simp [v,delta,Ne.symm hij]
  have hwj (a : ι) : w (j,a) = delta j a := by simp [w,u,Pi.sub_apply,hvj]
  have h₁ : C (outer v v) (j,b) (j,b) = 0 := by
    simp only [C, identityFactor_entry, outer, vecMulVec_apply, Pi.star_apply, hvj, zero_mul,
      mul_zero, Finset.sum_const_zero]
  have h₀₁ : C (outer v w) (i,b) (j,b) = J (j,b) (j,b) := by
    simp only [C, identityFactor_entry, outer, vecMulVec_apply, Pi.star_apply, hvi, hwj, delta,
      apply_ite star, star_zero, star_one, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨v, ?_⟩
  change ¬ (fromBlocks (C (outer w w)) (C (outer v w)) (C (outer w v)) (C (outer v v))).PosSemidef
  intro h
  have hs := block_scalar_coherence _ _ _ _ h (fun p => delta p (i,b)) (fun p => delta p (j,b))
  simp only [coordinate_sesq, h₁, h₀₁, Complex.zero_re, mul_zero, Real.sqrt_zero] at hs
  exact hJ (norm_le_zero_iff.mp hs)

#print axioms identity_factor_block_failure
#print axioms identity_factor_diagonal_failure

end WernerStage7
