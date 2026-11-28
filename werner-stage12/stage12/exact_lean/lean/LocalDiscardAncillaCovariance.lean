import LocalDiscardTransfer

open Matrix
open scoped BigOperators Kronecker

namespace WernerStage12

open WernerStage7 (sepBranch)
open WernerStage8 (Square Pair IsState rhoW)
open WernerStage9 (LocalUnitary elementaryTwirl weightedConj)

private theorem left_on_auxiliary {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (R : Square (ι × κ)) (K : Square κ) (a b : ι) (x y : κ) :
    (((1 : Square ι) ⊗ₖ K) * R) (a,x) (b,y) =
      ∑ z : κ, K x z * R (a,z) (b,y) := by
  change (∑ j : ι × κ, ((1 : Square ι) a j.1 * K x j.2) * R j (b,y)) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.one_apply]

private theorem right_on_auxiliary {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (R : Square (ι × κ)) (K : Square κ) (a b : ι) (x y : κ) :
    (R * ((1 : Square ι) ⊗ₖ K)) (a,x) (b,y) =
      ∑ z : κ, R (a,x) (b,z) * K z y := by
  change (∑ j : ι × κ, R (a,x) j * ((1 : Square ι) j.1 b * K j.2 y)) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.one_apply]

private theorem trace_auxiliary_conjugation {d m : ℕ}
    (R : Square ((Fin d × Fin m) × (Fin d × Fin m))) (V W : Square (Fin m))
    (hV : LocalUnitary V) (hW : LocalUnitary W) :
    localMarginal (sepBranch R ((1 : Square (Fin d)) ⊗ₖ V) ((1 : Square (Fin d)) ⊗ₖ W)) =
      localMarginal R := by
  let e := Equiv.prodProdProdComm (Fin d) (Fin d) (Fin m) (Fin m)
  let KLU := ((1 : Square (Fin d)) ⊗ₖ V) ⊗ₖ ((1 : Square (Fin d)) ⊗ₖ W)
  let K := V ⊗ₖ W
  let S := R.submatrix e e
  let Z := (1 : Square (Pair d)) ⊗ₖ K
  have hK : Kᴴ * K = 1 := by
    dsimp only [K]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hV.1, hW.1, one_kronecker_one]
  have hζ : KLU.submatrix e e = Z := by
    ext i j
    change (((1 : Square (Fin d)) i.1.1 j.1.1) * V i.2.1 j.2.1) *
      (((1 : Square (Fin d)) i.1.2 j.1.2) * W i.2.2 j.2.2) =
      ((1 : Square (Pair d)) i.1 j.1) * (V i.2.1 j.2.1 * W i.2.2 j.2.2)
    by_cases h₁ : i.1.1 = j.1.1 <;> by_cases h₂ : i.1.2 = j.1.2 <;>
      simp [Matrix.one_apply, Prod.ext_iff, h₁, h₂]
  have hreindex :
      (sepBranch R ((1 : Square (Fin d)) ⊗ₖ V) ((1 : Square (Fin d)) ⊗ₖ W)).submatrix e e =
        Z * S * Zᴴ := by
    change (KLU * R * KLUᴴ).submatrix e e = _
    rw [← submatrix_mul_equiv (KLU*R) KLUᴴ e e e, ← submatrix_mul_equiv KLU R e e e,
      ← conjTranspose_submatrix, hζ]
  ext p q
  let f (p : Pair d) (x : Pair m) := (p,x)
  let B := S.submatrix (f p) (f q)
  have hunc : localMarginal R p q = B.trace := rfl
  have hpre : localMarginal (sepBranch R ((1 : Square (Fin d)) ⊗ₖ V)
      ((1 : Square (Fin d)) ⊗ₖ W)) p q = ((Z * S * Zᴴ).submatrix (f p) (f q)).trace := by
    rw [← hreindex]
    rfl
  have hslice : (Z * S * Zᴴ).submatrix (f p) (f q) = K * B * Kᴴ := by
    rw [show Zᴴ = (1 : Square (Pair d)) ⊗ₖ Kᴴ by simp [Z, conjTranspose_kronecker]]
    ext x y
    change ((Z * S) * ((1 : Square (Pair d)) ⊗ₖ Kᴴ)) (p,x) (q,y) = _
    rw [right_on_auxiliary]
    simp_rw [show ∀ z : Pair m, (Z*S) (p,x) (q,z) = ∑ v, K x v * S (p,v) (q,z) from
      fun z => left_on_auxiliary S K p q x z]
    rfl
  rw [hpre, hunc, hslice, trace_mul_cycle, hK, one_mul]

/-- Unitaries on auxiliary registers disappear under the local partial trace. -/
theorem localMarginal_joint_conjugation {d m : ℕ}
    (R : Square ((Fin d × Fin m) × (Fin d × Fin m))) (U U' : Square (Fin d))
    (V W : Square (Fin m)) (hV : LocalUnitary V) (hW : LocalUnitary W) :
    localMarginal (sepBranch R (U ⊗ₖ V) (U' ⊗ₖ W)) =
      sepBranch (localMarginal R) U U' := by
  let J := sepBranch R ((1 : Square (Fin d)) ⊗ₖ V) ((1 : Square (Fin d)) ⊗ₖ W)
  have hf : sepBranch R (U ⊗ₖ V) (U' ⊗ₖ W) =
      sepBranch J (U ⊗ₖ (1 : Square (Fin m))) (U' ⊗ₖ (1 : Square (Fin m))) := by
    have ha : (U ⊗ₖ (1 : Square (Fin m))) * ((1 : Square (Fin d)) ⊗ₖ V) = U ⊗ₖ V := by
      rw [← mul_kronecker_mul, one_mul, mul_one]
    have hb : (U' ⊗ₖ (1 : Square (Fin m))) * ((1 : Square (Fin d)) ⊗ₖ W) = U' ⊗ₖ W := by
      rw [← mul_kronecker_mul, one_mul, mul_one]
    rw [← ha, ← hb]
    unfold J sepBranch
    rw [mul_kronecker_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hf, localMarginal_conjugation, trace_auxiliary_conjugation R V W hV hW]

/-- The retained marginal is Werner even if the shared principal unitary rotates the auxiliaries. -/
theorem marginal_is_werner_of_joint_covariance {d m : ℕ} (hd : 2 ≤ d)
    {τ : Square ((Fin d × Fin m) × (Fin d × Fin m))} (hτ : IsState τ)
    (hcov : ∀ U : Square (Fin d), LocalUnitary U →
      ∃ V W : Square (Fin m), LocalUnitary V ∧ LocalUnitary W ∧
        sepBranch τ (U ⊗ₖ V) (U ⊗ₖ W) = τ) :
    ∃ α : ℝ, localMarginal τ = rhoW d α ∧
      (α < -(1 : ℝ)/d ↔ (retainedSwap d m * τ).trace.re < 0) := by
  have hfix : elementaryTwirl (localMarginal τ) = localMarginal τ := by
    obtain ⟨n, w, U, _, hw, hU, h⟩ := WernerStage9.elementaryTwirl_finite hd
    rw [h]
    have hbranch (j : Fin n) : sepBranch (localMarginal τ) (U j) (U j) = localMarginal τ := by
      obtain ⟨V,W,hV,hW,he⟩ := hcov (U j) (hU j)
      rw [← localMarginal_joint_conjugation τ (U j) (U j) V W hV hW, he]
    simp only [weightedConj, hbranch, ← Finset.sum_smul, hw, one_smul]
  obtain ⟨α, hr, hh⟩ := elementaryTwirl_npt_parameter hd (localMarginal_state hτ)
  exact ⟨α, hfix.symm.trans hr, by rw [retainedSwap_trace]; exact hh⟩

#print axioms localMarginal_joint_conjugation
#print axioms marginal_is_werner_of_joint_covariance

end WernerStage12


