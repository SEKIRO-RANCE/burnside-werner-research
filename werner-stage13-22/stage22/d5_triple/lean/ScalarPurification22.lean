module

public import SignedTensor22
public import AlgebraicSeed22
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace WernerStage7
end WernerStage7

namespace WernerStage7Scalars
end WernerStage7Scalars

namespace WernerStage8
end WernerStage8

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage22

noncomputable section

open WernerStage7 (SepReach sepBranch_reachable sepSum sepSum_reachable pairPack
  isotropicComplex bellComplex twirlRaw twirlLocal twirl_raw_isotropic trace_real_of_psd
  bellComplex_real_of_psd re_bellComplex)
open WernerStage7Scalars
open WernerStage8 (Square Qubit delta Pair Index rhoW rhoCopies normalization bellNumerator bellBound
  IsNPT MainA MainB separableOutput krausBranch sepReach_double_copies)

set_option allowUnsafeReducibility true in
attribute [local reducible] WernerStage7.Square WernerStage7.Pair WernerStage7.Qubit WernerStage7.TwirlBranch
  WernerStage8.Square WernerStage8.Pair WernerStage8.Index WernerStage8.Qubit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

-- The two-qubit recurrence identities from Stage 7 are independent of the input dimension.
private def shift (m a : Fin 2) : Fin 2 := if m = 0 then a else 1-a

private def roundFilter (m : Fin 2) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun a p => delta p (a, shift m a)

private def roundRaw (T : Square Qubit) : Square Qubit :=
  sepSum (pairPack T T) roundFilter roundFilter

private theorem roundRaw_entry (T : Square Qubit) (i j : Qubit) :
    roundRaw T i j = ∑ m : Fin 2, T i j *
      T (shift m i.1, shift m i.2) (shift m j.1, shift m j.2) := by
  rw [roundRaw, sepSum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  let sel (p : Qubit) := ((p.1,shift m p.1),(p.2,shift m p.2))
  let K := roundFilter m ⊗ₖ roundFilter m
  have hK (a : Qubit) (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
      K a p = delta p (sel a) := by
    change (delta p.1 (sel a).1 : ℂ) * delta p.2 (sel a).2 = delta p (sel a)
    by_cases h₁ : p.1 = (sel a).1 <;> by_cases h₂ : p.2 = (sel a).2 <;>
      simp [delta, Prod.ext_iff, h₁, h₂]
  change (∑ q, (∑ p, K i p * pairPack T T p q) * star (K j q)) = _
  simp only [hK, delta, ite_mul, mul_ite, apply_ite star, star_zero, star_one, zero_mul, mul_zero,
    one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem iso_entry (t f : ℂ) (i j : Qubit) :
    isotropicComplex t f i j = ((t-f)/3) * delta i j +
      (f-(t-f)/3) * ((1/2 : ℂ) * delta i.1 i.2 * delta j.1 j.2) := by
  change ((t-f)/3) * (1 : Square Qubit) i j + _ = _
  rw [show (1 : Square Qubit) i j = delta i j by simp [delta, Matrix.one_apply]]
  rfl

private theorem bell_entries (T : Square Qubit) :
    bellComplex T = (T (0,0) (0,0) + T (0,0) (1,1) + T (1,1) (0,0) + T (1,1) (1,1))/2 := by
  change ((∑ p : Qubit, ∑ q : Qubit, delta p.1 p.2 * delta q.1 q.2 * T p q) / 2 : ℂ) = _
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, delta]
  ring

private theorem iso_stats (t f : ℂ) :
    (isotropicComplex t f).trace = t ∧ bellComplex (isotropicComplex t f) = f := by
  constructor
  · simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, iso_entry]
    norm_num [delta]
    ring
  · rw [bell_entries]
    norm_num [iso_entry, delta]
    ring

private theorem round_stats (t f : ℂ) :
    let q := (t-f)/3
    (roundRaw (isotropicComplex t f)).trace = (f+q)^2 + 4*q^2 ∧
      bellComplex (roundRaw (isotropicComplex t f)) = f^2 + q^2 := by
  constructor
  · simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, roundRaw_entry,
      iso_entry]
    norm_num [shift, delta]
    ring
  · rw [bell_entries]
    simp only [roundRaw_entry, Fin.sum_univ_two, iso_entry]
    norm_num [shift, delta]
    ring

private theorem isotropic_scale (s t f : ℂ) :
    s • isotropicComplex t f = isotropicComplex (s*t) (s*f) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, iso_entry, iso_entry]
  ring

private theorem twirl_reach (T : Square Qubit) : SepReach T (twirlRaw T) :=
  sepSum_reachable T twirlLocal (fun j => (twirlLocal j).map star)

private def QubitReach (d : ℕ) (α f : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ t : ℝ, 0 < t ∧
    SepReach (rhoCopies d k α) (isotropicComplex (t : ℂ) ((t*f : ℝ) : ℂ))

private theorem reach_seed {d k : ℕ} {α : ℝ} (hρ : (rhoW d α).PosSemidef)
    (hk : 1 ≤ k) (T : Square Qubit) (hT : SepReach (rhoCopies d k α) T)
    (hp : 0 < T.trace.re) : QubitReach d α (bellNumerator T / T.trace.re) := by
  have hpos := hT.posSemidef (rho_copies_posSemidef hρ k)
  refine ⟨k,hk,192*T.trace.re,by positivity,?_⟩
  have ht := hT.trans (twirl_reach T)
  rw [twirl_raw_isotropic, isotropic_scale, ← trace_real_of_psd T hpos,
    ← bellComplex_real_of_psd T hpos] at ht
  convert ht using 2
  · push_cast
    rfl
  · have he : 192*T.trace.re * (bellNumerator T / T.trace.re) = 192*bellNumerator T := by
      field_simp [hp.ne']
    rw [he]
    push_cast
    rfl

private theorem reach_step {d : ℕ} {α f : ℝ} (prev : QubitReach d α f) :
    QubitReach d α (recurrence f) := by
  obtain ⟨k,hk,t,ht,h⟩ := prev
  let a : ℝ := (f+(1-f)/3)^2 + 4*((1-f)/3)^2
  have hrec : recurrence f = (f^2 + ((1-f)/3)^2) / a ∧ 0 < a :=
    recurrence_from_pair_weights f
  let T := isotropicComplex (t : ℂ) ((t*f : ℝ) : ℂ)
  have hround : SepReach (rhoCopies d (k+k) α) (roundRaw T) :=
    (sepReach_double_copies h).trans (sepSum_reachable (pairPack T T) roundFilter roundFilter)
  have hs := hround.trans (twirl_reach (roundRaw T))
  have hstats := round_stats (t : ℂ) ((t*f : ℝ) : ℂ)
  have htrace : (roundRaw T).trace = ((t^2*a : ℝ) : ℂ) := by
    rw [hstats.1]
    dsimp [a]
    push_cast
    ring
  have hbell : bellComplex (roundRaw T) = ((t^2*a*recurrence f : ℝ) : ℂ) := by
    rw [hstats.2, hrec.1]
    push_cast
    have ha : (a : ℂ) ≠ 0 := by exact_mod_cast hrec.2.ne'
    field_simp [ha]
  rw [twirl_raw_isotropic, isotropic_scale, htrace, hbell] at hs
  refine ⟨k+k, by omega, 192*(t^2*a), ?_, ?_⟩
  · have := hrec.2
    positivity
  · convert hs using 2 <;> push_cast <;> ring

private theorem reach_iterate {d : ℕ} {α : ℝ} (f : ℝ) (h : QubitReach d α f) (n : ℕ) :
    QubitReach d α ((recurrence^[n]) f) := by
  induction n with
  | zero => exact h
  | succ n step =>
    rw [Function.iterate_succ_apply']
    exact reach_step step

private theorem reachable_le {d : ℕ} {α : ℝ} (hm : MainA d α) {f : ℝ}
    (h : QubitReach d α f) : f ≤ bellBound := by
  obtain ⟨k,hk,t,ht,m,A,B,h⟩ := h
  change isotropicComplex (↑t) (↑(t*f)) = separableOutput α A B at h
  have hs := iso_stats (t : ℂ) ((t*f : ℝ) : ℂ)
  have hp : (separableOutput α A B).trace.re = t := by rw [← h, hs.1, Complex.ofReal_re]
  have hf : bellNumerator (separableOutput α A B) = t*f := by
    change WernerStage7.bellNumerator (separableOutput α A B) = _
    rw [← re_bellComplex, ← h, hs.2, Complex.ofReal_re]
  have hb := hm k hk m A B (hp.symm ▸ ht)
  rw [hp,hf] at hb
  exact le_of_mul_le_mul_left (by simpa only [mul_comm bellBound t] using hb) ht

/-- Any universal bound strictly below unit Bell fidelity excludes every negative rank-two seed. -/
theorem mainA_implies_mainB {d : ℕ} {α : ℝ} (hnorm : 0 < normalization d α)
    (hρ : (rhoW d α).PosSemidef) (hA : MainA d α) : MainB d α := by
  intro k hk X hr
  by_contra! hQ
  obtain ⟨A,B,ht,hf⟩ := seed_from_negative_Q_algebraic hnorm k (rho_copies_posSemidef hρ k) X hr hQ
  let T := krausBranch α A B
  let f := bellNumerator T / T.trace.re
  have h₀ : 1/2 < f := (lt_div_iff₀ ht).2 (by linarith)
  have hBase : QubitReach d α f := reach_seed hρ hk T
    (sepBranch_reachable (rhoCopies d k α) A B) ht
  have hCap : bellBound < 1 := by
    unfold bellBound
    have h : Real.sqrt 2 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  obtain ⟨n,hn⟩ := recurrence_crosses f bellBound h₀ hCap
  exact (not_lt_of_ge (reachable_le hA (reach_iterate f hBase n))) hn

#print axioms mainA_implies_mainB

end

end WernerStage22

