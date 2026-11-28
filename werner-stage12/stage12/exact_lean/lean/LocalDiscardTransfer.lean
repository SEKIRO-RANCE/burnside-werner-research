import Stage9Twirl
import stage8.all_d8.lean.Purification

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage12

open WernerStage8 (Square Pair bellNumerator bellBound IsState rhoW MainA MainB swapMatrix)
open WernerStage7 (sepBranch sepSum SepReach sepSum_reachable pairPack)
open WernerStage9 (LocalUnitary elementaryTwirl FiniteLocalAverage weightedConj)

variable {A B E F : Type}

/-- A tensor power indexed by the two words of local basis labels. -/
noncomputable def tensorCopies [Fintype A] [Fintype B] (ρ : Square (A × B)) (k : ℕ) :
    Square ((Fin k → A) × (Fin k → B)) :=
  fun p q => ∏ i : Fin k, ρ (p.1 i, p.2 i) (q.1 i, q.2 i)

/-- The all-copy Bell bound for an arbitrary finite bipartite matrix. -/
def MainAState [Fintype A] [Fintype B] (ρ : Square (A × B)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ T : Square (Pair 2),
    SepReach (tensorCopies ρ k) T → 0 < T.trace.re → bellNumerator T ≤ bellBound * T.trace.re

theorem mainAState_werner_iff (d : ℕ) (α : ℝ) : MainAState (rhoW d α) ↔ MainA d α := by
  constructor
  · intro h k hk m X Y ht
    exact h k hk _ (sepSum_reachable _ X Y) ht
  · intro h k hk T hr ht
    obtain ⟨n, X, Y, rfl⟩ := hr
    exact h k hk n X Y ht

set_option backward.isDefEq.respectTransparency false in
/-- Every finite separable operation remains available on each tensor power. -/
theorem reach_tensorCopies [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    {ρ : Square (A × B)} {σ : Square (E × F)} (h : SepReach ρ σ) (k : ℕ) :
    SepReach (tensorCopies ρ k) (tensorCopies σ k) := by
  induction k with
  | zero =>
    let liftA : Matrix (Fin 0 → E) (Fin 0 → A) ℂ := fun _ _ => 1
    let liftB : Matrix (Fin 0 → F) (Fin 0 → B) ℂ := fun _ _ => 1
    have he : sepBranch (tensorCopies ρ 0) liftA liftB = tensorCopies σ 0 := by
      ext i j
      simp [sepBranch, tensorCopies, liftA, liftB, Matrix.mul_apply, Fintype.card_prod]
    exact he ▸ WernerStage7.sepBranch_reachable (tensorCopies ρ 0) liftA liftB
  | succ k ih =>
    let split (X : Type) : (Fin (k+1) → X) ≃ X × (Fin k → X) :=
      (Fin.consEquiv (fun _ : Fin (k+1) => X)).symm
    have eq {X Y : Type} [Fintype X] [Fintype Y] (S : Square (X × Y)) :
        tensorCopies S (k+1) = (pairPack S (tensorCopies S k)).submatrix
          ((split X).prodCongr (split Y)) ((split X).prodCongr (split Y)) := by
      ext p q
      unfold tensorCopies
      rw [Fin.prod_univ_succ]
      rfl
    rw [eq ρ, eq σ]
    exact WernerStage8.reach_reindex_output
      ((h.pack ih).reindex_input (split A) (split B)) (split E) (split F)

theorem mainAState_of_reach [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    {ρ : Square (A × B)} {σ : Square (E × F)} (h : SepReach ρ σ) (hρ : MainAState ρ) :
    MainAState σ :=
  fun k hk T ht hp => hρ k hk T ((reach_tensorCopies h k).trans ht) hp

/-- In the physical order `(A₁,A₂),(B₁,B₂)`, contract the two ancillary indices. -/
def localMarginal [Fintype E] [Fintype F] (ρ : Square ((A × E) × (B × F))) :
    Square (A × B) :=
  fun p q => ∑ x : E × F, ρ ((p.1,x.1),(p.2,x.2)) ((q.1,x.1),(q.2,x.2))

private def slice [DecidableEq A] [DecidableEq E] (e : E) : Matrix A (A × E) ℂ :=
  fun a p => WernerStage8.delta p (a,e)

private theorem delta_prod [DecidableEq A] [DecidableEq B] (p q : A × B) :
    (WernerStage8.delta p q : ℂ) = WernerStage8.delta p.1 q.1 * WernerStage8.delta p.2 q.2 := by
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;>
    simp [WernerStage8.delta, Prod.ext_iff, h₁, h₂]

private theorem slice_branch [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq F]
    (ρ : Square ((A × E) × (B × F))) (x : E × F) (p q : A × B) :
    sepBranch ρ (slice x.1) (slice x.2) p q =
      ρ ((p.1,x.1),(p.2,x.2)) ((q.1,x.1),(q.2,x.2)) := by
  let K : Matrix (A × B) ((A × E) × (B × F)) ℂ := (slice x.1) ⊗ₖ (slice x.2)
  have hK (a : A × B) (b : (A × E) × (B × F)) :
      K a b = WernerStage8.delta b ((a.1,x.1),(a.2,x.2)) :=
    (delta_prod b ((a.1,x.1),(a.2,x.2))).symm
  change (∑ j, (∑ i, K p i * ρ i j) * star (K q j)) = _
  simp only [hK,
    WernerStage8.delta, ite_mul, mul_ite, apply_ite star, star_zero, star_one, zero_mul, mul_zero,
    one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem localMarginal_reach [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    (ρ : Square ((A × E) × (B × F))) : SepReach ρ (localMarginal ρ) := by
  classical
  have h : localMarginal ρ =
      sepSum ρ (fun x : E × F => slice x.1) (fun x : E × F => slice x.2) := by
    ext p q
    simp [localMarginal, sepSum, Matrix.sum_apply, slice_branch]
  rw [h]
  exact sepSum_reachable _ _ _

theorem localMarginal_trace [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    (ρ : Square ((A × E) × (B × F))) : (localMarginal ρ).trace = ρ.trace := by
  rw [Matrix.trace, Matrix.trace]
  change (∑ p : A × B, ∑ x : E × F, ρ ((p.1,x.1),(p.2,x.2)) ((p.1,x.1),(p.2,x.2))) = _
  let e := Equiv.prodProdProdComm A B E F
  exact (Fintype.sum_prod_type (fun (z : (A × B) × (E × F)) => ρ (e z) (e z))).symm.trans
    (e.sum_comp (fun x => ρ x x))

theorem localMarginal_state [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    {ρ : Square ((A × E) × (B × F))} (hρ : IsState ρ) : IsState (localMarginal ρ) :=
  ⟨(localMarginal_reach ρ).posSemidef hρ.1, (localMarginal_trace ρ).trans hρ.2⟩

/-- The same Bell fidelity bound holds after discarding both local ancillas. -/
theorem main_a_local_discard [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    {τ : Square ((A × E) × (B × F))} (hτ : MainAState τ) : MainAState (localMarginal τ) :=
  mainAState_of_reach (localMarginal_reach τ) hτ

#print axioms main_a_local_discard
#print axioms mainAState_werner_iff
#print axioms localMarginal_state

open WernerStage8 (normalization IsNPT)
open scoped ComplexOrder

private theorem sepBranch_comp [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    {G H : Type} (ρ : Square (A × B)) (U : Matrix E A ℂ) (V : Matrix F B ℂ)
    (X : Matrix G E ℂ) (Y : Matrix H F ℂ) :
    sepBranch (sepBranch ρ U V) X Y = sepBranch ρ (X * U) (Y * V) := by
  unfold sepBranch
  rw [mul_kronecker_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem slice_mul [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (U : Square A) (e : E) :
    slice e * (U ⊗ₖ (1 : Square E)) = U * slice e := by
  ext a p
  change (∑ z : A × E, WernerStage8.delta z (a,e) *
    (U z.1 p.1 * (1 : Square E) z.2 p.2)) =
    ∑ b : A, U a b * WernerStage8.delta p (b,e)
  calc
    _ = U a p.1 * (1 : Square E) e p.2 := by
      simp only [WernerStage8.delta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := by
      simp only [Matrix.one_apply, WernerStage8.delta, Prod.ext_iff, mul_ite, mul_one, mul_zero]
      by_cases h : p.2 = e
      · simp [h, Finset.sum_ite_eq, eq_comm]
      · simp [h, Ne.symm h]

/-- Discarding local auxiliary coordinates commutes with conjugation on the retained systems. -/
theorem localMarginal_conjugation [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] (ρ : Square ((A × E) × (B × F))) (U : Square A) (V : Square B) :
    localMarginal (sepBranch ρ (U ⊗ₖ (1 : Square E)) (V ⊗ₖ (1 : Square F))) =
      sepBranch (localMarginal ρ) U V := by
  classical
  have h (S : Square ((A × E) × (B × F))) :
      localMarginal S = sepSum S (fun (x : E × F) => slice x.1) (fun x => slice x.2) := by
    ext p q
    simp [localMarginal, sepSum, Matrix.sum_apply, slice_branch]
  rw [h, h]
  unfold sepSum
  simp only [sepBranch_comp, slice_mul]
  simp only [sepBranch, Matrix.mul_sum, Matrix.sum_mul, mul_kronecker_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- Invariance under every diagonal unitary acting on the two retained registers. -/
def DiagonalCovariant {d m : ℕ} (ρ : Square ((Fin d × Fin m) × (Fin d × Fin m))) : Prop :=
  ∀ U : Square (Fin d), LocalUnitary U →
    sepBranch ρ (U ⊗ₖ (1 : Square (Fin m))) (U ⊗ₖ (1 : Square (Fin m))) = ρ

/-- The physical-coordinate matrix of the swap of the retained registers. -/
def retainedSwap (d m : ℕ) : Square ((Fin d × Fin m) × (Fin d × Fin m)) :=
  WernerStage7.pairPack (swapMatrix d) (1 : Square (Pair m))

theorem retainedSwap_trace {d m : ℕ}
    (ρ : Square ((Fin d × Fin m) × (Fin d × Fin m))) :
    (retainedSwap d m * ρ).trace = (swapMatrix d * localMarginal ρ).trace := by
  let e := Equiv.prodProdProdComm (Fin d) (Fin d) (Fin m) (Fin m)
  let σ : Pair d × Pair m ≃ Pair d × Pair m :=
    (Equiv.prodComm (Fin d) (Fin d)).prodCongr (Equiv.refl (Pair m))
  have h₁ (p : Pair d × Pair m) (q : (Fin d × Fin m) × (Fin d × Fin m)) :
      retainedSwap d m (e p) q = if q = e (σ p) then 1 else 0 := by
    obtain ⟨r,rfl⟩ := e.surjective q
    change WernerStage8.delta p.1 (r.1.2,r.1.1) * (1 : Square (Pair m)) p.2 r.2 =
      if e r = e (σ p) then 1 else 0
    have hp : p.1 = (r.1.2,r.1.1) ↔ r.1 = (p.1.2,p.1.1) := by
      simp [Prod.ext_iff, eq_comm, and_comm]
    simp only [Equiv.apply_eq_iff_eq, Prod.ext_iff (x := r), WernerStage8.delta, hp, Matrix.one_apply]
    change (if r.1 = (p.1.2,p.1.1) then (1 : ℂ) else 0) * (if p.2 = r.2 then 1 else 0) =
      if r.1 = (p.1.2,p.1.1) ∧ r.2 = p.2 then 1 else 0
    split_ifs <;> simp_all [eq_comm]
  have h₂ (p q : Pair d) : swapMatrix d p q = if q = (p.2,p.1) then 1 else 0 := by
    unfold swapMatrix WernerStage8.delta
    congr 1
    simp [Prod.ext_iff, eq_comm, and_comm]
  rw [Matrix.trace, Matrix.trace]
  rw [← e.sum_comp (fun q => Matrix.diag (retainedSwap d m * ρ) q)]
  simp only [Matrix.diag_apply, Matrix.mul_apply, h₁, h₂, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, localMarginal]
  exact Fintype.sum_prod_type _

private theorem swap_expectation_le {d : ℕ} {ρ : Square (Pair d)} (hρ : IsState ρ) :
    (swapMatrix d * ρ).trace.re ≤ 1 := by
  let D := (1 : Square (Pair d)) - swapMatrix d
  have hD : Dᴴ = D := by simp [D, (WernerStage9.swapMatrix_hermitian d).eq]
  have hDD : D * D = (2 : ℂ) • D := by
    rw [two_smul]
    dsimp only [D]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, one_mul, mul_one, WernerStage9.swapMatrix_sq]
    abel
  have h := (Complex.nonneg_iff.mp (hρ.1.mul_mul_conjTranspose_same D).trace_nonneg).1
  rw [hD, trace_mul_cycle, hDD, Matrix.smul_mul, trace_smul, smul_eq_mul] at h
  dsimp only [D] at h
  rw [Matrix.sub_mul, one_mul, trace_sub, hρ.2] at h
  simp [Complex.mul_re] at h
  linarith

theorem elementaryTwirl_npt_parameter {d : ℕ} (hd : 2 ≤ d) {ρ : Square (Pair d)}
    (hρ : IsState ρ) :
    ∃ α : ℝ, elementaryTwirl ρ = rhoW d α ∧
      (α < -(1 : ℝ)/d ↔ (swapMatrix d * ρ).trace.re < 0) := by
  let s := (swapMatrix d * ρ).trace.re
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by positivity
  have hden : 0 < (d : ℝ) - s := by
    linarith [swap_expectation_le hρ]
  refine ⟨((d : ℝ)*s - 1)/(d-s), WernerStage9.elementaryTwirl_eq_rhoW hd hρ, ?_⟩
  rw [div_lt_iff₀ hden, ← mul_lt_mul_iff_left₀ hd₀]
  have he : -(1 : ℝ)/d * (d-s) * d = -(d-s) := by
    field_simp [hd₀.ne']
  rw [he]
  change ((d : ℝ)*s - 1)*d < -(d-s) ↔ s < 0
  have hD : 0 < (d : ℝ)^2 - 1 := by nlinarith
  constructor
  · intro h
    by_contra! hs
    nlinarith only [h, mul_nonneg hD.le hs]
  · intro h
    nlinarith only [mul_neg_of_pos_of_neg hD h]

theorem marginal_is_werner_of_covariant {d m : ℕ} (hd : 2 ≤ d)
    {τ : Square ((Fin d × Fin m) × (Fin d × Fin m))} (hτ : IsState τ)
    (hcov : DiagonalCovariant τ) :
    ∃ α : ℝ, localMarginal τ = rhoW d α ∧
      (α < -(1 : ℝ)/d ↔ (retainedSwap d m * τ).trace.re < 0) := by
  have hfix : elementaryTwirl (localMarginal τ) = localMarginal τ := by
    obtain ⟨n, w, U, _, hw, hU, h⟩ := WernerStage9.elementaryTwirl_finite hd
    rw [h]
    have hbranch (j : Fin n) : sepBranch (localMarginal τ) (U j) (U j) = localMarginal τ := by
      rw [← localMarginal_conjugation, hcov (U j) (hU j)]
    simp only [weightedConj, hbranch, ← Finset.sum_smul, hw, one_smul]
  obtain ⟨α, hr, hh⟩ := elementaryTwirl_npt_parameter hd (localMarginal_state hτ)
  exact ⟨α, hfix.symm.trans hr, by rw [retainedSwap_trace]; exact hh⟩

#print axioms localMarginal_conjugation
#print axioms retainedSwap_trace
#print axioms marginal_is_werner_of_covariant

end WernerStage12






