import Stage7LegacyChallenge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate ComplexOrder

namespace WernerStage4

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

abbrev Local (d : ℕ) := Fin d × Fin d
abbrev Word (d k : ℕ) := Fin k → Local d

def vector {d k : ℕ} (X : Op d k) (u : Word d k) : ℂ :=
  X (fun i => (u i).1) (fun i => (u i).2)

def unitEntry {d : ℕ} (u v : Local d) : ℂ := if u = v then 1 else 0
def phi {d : ℕ} (u v : Local d) : ℂ :=
  if u.1 = u.2 ∧ v.1 = v.2 then 1 else 0

private def masked {d k : ℕ} (f g : Local d → Local d → ℂ)
    (s : Finset (Fin k)) (u v : Word d k) : ℂ :=
  (∏ i ∈ s, f (u i) (v i)) * ∏ i ∈ sᶜ, g (u i) (v i)

def form {ι : Type*} [Fintype ι] (x : ι → ℂ) (A : ι → ι → ℂ) : ℂ :=
  ∑ u, ∑ v, conj (x u) * (A u v * x v)

private theorem form_expansion {d k : ℕ} (x : Word d k → ℂ)
    (f g : Local d → Local d → ℂ) (a : ℂ) :
    form x (fun u v => ∏ i, (a * f (u i) (v i) + g (u i) (v i))) =
      ∑ s : Finset (Fin k), a ^ s.card * form x (masked f g s) := by
  unfold form masked
  simp_rw [Fintype.prod_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.sum_mul, Finset.mul_sum]
  let body : Word d k → Word d k → Finset (Fin k) → ℂ := fun u v s =>
    conj (x u) * (((a ^ s.card * ∏ i ∈ s, f (u i) (v i)) * ∏ i ∈ sᶜ, g (u i) (v i)) * x v)
  calc
    _ = ∑ u, ∑ s, ∑ v, body u v s :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ v, body u v s := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => by unfold body; ring

private def TracePair {d k : ℕ} (s : Finset (Fin k)) (u v : Word d k) : Prop :=
  (∀ i ∈ s, (u i).1 = (u i).2 ∧ (v i).1 = (v i).2) ∧ (∀ i ∉ s, u i = v i)

private instance {d k : ℕ} (s : Finset (Fin k)) (u v : Word d k) : Decidable (TracePair s u v) := by
  unfold TracePair
  infer_instance

private def traceWord {d k : ℕ} (s : Finset (Fin k)) (x : Outside s → Local d)
    (z : s → Fin d) : Word d k :=
  fun i => if hi : i ∈ s then (z ⟨i, hi⟩, z ⟨i, hi⟩) else x ⟨i, hi⟩

private theorem vector_traceWord {d k : ℕ} (X : Op d k) (s : Finset (Fin k))
    (x : Outside s → Local d) (z : s → Fin d) :
    vector X (traceWord s x z) = X (splice s (fun i => (x i).1) z) (splice s (fun i => (x i).2) z) := by
  unfold vector
  congr 1 <;> funext i <;> by_cases hi : i ∈ s <;> simp [hi, traceWord, splice]

private def tracePairEquiv {d k : ℕ} (s : Finset (Fin k)) :
    ((Outside s → Local d) × (s → Fin d) × (s → Fin d)) ≃
      {uv : Word d k × Word d k // TracePair s uv.1 uv.2} where
  toFun b := ⟨(traceWord s b.1 b.2.1, traceWord s b.1 b.2.2),
    ⟨fun i hi => by simp [traceWord, hi], fun i hi => by simp [traceWord, hi]⟩⟩
  invFun uv := (fun i => uv.val.1 i, fun i => (uv.val.1 i).1, fun i => (uv.val.2 i).1)
  left_inv b := by
    rcases b with ⟨x, z, w⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i
    · exact dite_eq_right i.property
    · simp [traceWord, i.property]
    · simp [traceWord, i.property]
  right_inv uv := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i ∈ s
    · simp only [traceWord, hi, dite_true]; exact Prod.ext rfl (uv.property.1 i hi).1
    · simp [traceWord, hi]
    · simp only [traceWord, hi, dite_true]; exact Prod.ext rfl (uv.property.1 i hi).2
    · simpa [traceWord, hi] using uv.property.2 i hi

private theorem trace_kernel {d k : ℕ} (s : Finset (Fin k)) (u v : Word d k) :
    masked phi unitEntry s u v = if TracePair s u v then 1 else 0 := by
  classical
  by_cases h : TracePair s u v
  · have h₁ : ∏ i ∈ s, phi (u i) (v i) = 1 :=
      Finset.prod_eq_one fun i hi => ite_eq_left (h.1 i hi)
    have h₂ : ∏ i ∈ sᶜ, unitEntry (u i) (v i) = 1 :=
      Finset.prod_eq_one fun i hi => ite_eq_left (h.2 i (Finset.mem_compl.mp hi))
    simp [masked, h, h₁, h₂]
  · simp only [h, ite_false, masked]
    by_cases ha : ∀ i ∈ s, (u i).1 = (u i).2 ∧ (v i).1 = (v i).2
    · have he : ¬ ∀ i ∉ s, u i = v i := fun h' => h ⟨ha, h'⟩
      push Not at he
      obtain ⟨i, hi, hv⟩ := he
      rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (show unitEntry (u i) (v i) = 0 from ite_eq_right hv),
        mul_zero]
    · push Not at ha
      obtain ⟨i, hi, hv⟩ := ha
      have hv' : ¬ ((u i).1 = (u i).2 ∧ (v i).1 = (v i).2) := fun hb => hv hb.1 hb.2
      rw [Finset.prod_eq_zero hi (show phi (u i) (v i) = 0 from ite_eq_right hv'), zero_mul]

private theorem form_trace {d k : ℕ} (X : Op d k) (s : Finset (Fin k)) :
    form (vector X) (masked phi unitEntry s) = (frobeniusSq (partialTrace s X) : ℂ) := by
  classical
  let term := fun (uv : Word d k × Word d k) => conj (vector X uv.1) * vector X uv.2
  calc
    _ = ∑ uv : Word d k × Word d k, if TracePair s uv.1 uv.2 then term uv else 0 := by
      rw [Fintype.sum_prod_type]
      unfold form
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : TracePair s u v <;> simp [trace_kernel, h, term]
    _ = ∑ uv : {uv : Word d k × Word d k // TracePair s uv.1 uv.2}, term uv.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun uv => by simp) term
    _ = ∑ (x : Outside s → Local d), ∑ z : s → Fin d, ∑ w : s → Fin d,
          conj (vector X (traceWord s x z)) * vector X (traceWord s x w) := by
      rw [← (tracePairEquiv s).sum_comp (fun uv => term uv.val)]
      simp only [Fintype.sum_prod_type]
      rfl
    _ = (frobeniusSq (partialTrace s X) : ℂ) := by
      let e := Equiv.arrowProdEquivProdArrow (Outside s) (fun _ => Fin d) (fun _ => Fin d)
      rw [← e.symm.sum_comp (fun x : Outside s → Local d =>
        ∑ z : s → Fin d, ∑ w : s → Fin d, conj (vector X (traceWord s x z)) * vector X (traceWord s x w))]
      unfold frobeniusSq partialTrace
      simp only [Fintype.sum_prod_type, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
        map_sum, Finset.sum_mul, Finset.mul_sum, vector_traceWord, e, Equiv.arrowProdEquivProdArrow_symm_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem form_Q {d k : ℕ} (α : ℝ) (X : Op d k) :
    form (vector X) (fun u v => ∏ i, ((α : ℂ) * phi (u i) (v i) + unitEntry (u i) (v i))) =
      (qWord α X : ℂ) := by
  rw [form_expansion, qWord, Complex.ofReal_sum]
  simp_rw [form_trace, Complex.ofReal_mul, Complex.ofReal_pow]

def diagonal {d : ℕ} (u : Local d) : ℂ := if u.1 = u.2 then 1 else 0

theorem phi_diagonal {d : ℕ} (u v : Local d) : phi u v = diagonal u * diagonal v := by
  by_cases h : u.1 = u.2 <;> by_cases g : v.1 = v.2 <;> simp [phi, diagonal, h, g]

noncomputable def hit {d : ℕ} (u v : Local d) : ℂ := phi u v / (d : ℂ)

noncomputable def miss {d : ℕ} (u v : Local d) : ℂ := unitEntry u v - hit u v

noncomputable def block {d : ℕ} (selected : Bool) (u v : Local d) : ℂ :=
  if selected then hit u v else miss u v

private theorem diagonal_sq_sum (d : ℕ) : ∑ b : Local d, diagonal b * diagonal b = (d : ℂ) := by
  rw [Fintype.sum_prod_type]
  simp [diagonal, Finset.sum_ite_eq]

private theorem hit_symm {d : ℕ} (u v : Local d) : hit u v = hit v u := by
  simp_rw [hit, phi_diagonal, mul_comm (diagonal u)]

@[simp] private theorem conj_hit {d : ℕ} (u v : Local d) : conj (hit u v) = hit u v := by
  unfold hit phi
  split <;> simp

@[simp] private theorem conj_unit {d : ℕ} (u v : Local d) : conj (unitEntry u v) = unitEntry u v := by
  unfold unitEntry
  split <;> simp

private theorem hit_gram {d : ℕ} (hd : 0 < d) (u v : Local d) :
    ∑ b : Local d, hit b u * hit b v = hit u v := by
  have h : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [hit, phi_diagonal]
  trans (∑ b : Local d, diagonal b * diagonal b) * (diagonal u * diagonal v / (d : ℂ)^2)
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    field_simp
  · rw [diagonal_sq_sum]
    field_simp

private theorem block_gram {d : ℕ} (hd : 0 < d) (selected : Bool) (u v : Local d) :
    ∑ b : Local d, conj (block selected b u) * block selected b v = block selected u v := by
  cases selected
  · simp only [block, Bool.false_eq_true, ite_false, miss, map_sub, conj_unit, conj_hit,
      sub_mul, mul_sub, Finset.sum_sub_distrib, hit_gram hd]
    simp [unitEntry, hit_symm v u, eq_comm]
  · simpa [block] using hit_gram hd u v

private theorem block_decomposition {d : ℕ} (hd : 0 < d) (α : ℝ) (u v : Local d) :
    (α : ℂ) * phi u v + unitEntry u v =
      ((1 + d * α : ℝ) : ℂ) * block true u v + block false u v := by
  have h : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_natCast,
    block, ite_true, Bool.false_eq_true, ite_false, hit, miss]
  field_simp; ring

noncomputable def weight {d k : ℕ} (X : Op d k) (s : Finset (Fin k)) : ℝ :=
  (form (vector X) (masked (block true) (block false) s)).re

noncomputable def profile {d k : ℕ} (X : Op d k) (j : Fin (k + 1)) : ℝ :=
  ∑ s : Finset (Fin k) with s.card = j.val, weight X s

theorem numHits_lt {k : ℕ} (s : Finset (Fin k)) : s.card < k + 1 :=
  Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)

theorem sum_by_hits {k : ℕ} (w : Finset (Fin k) → ℝ) (c : Fin (k + 1) → ℝ) :
    (∑ s : Finset (Fin k), c ⟨s.card, numHits_lt s⟩ * w s) =
      ∑ j, c j * (∑ s : Finset (Fin k) with s.card = j.val, w s) := by
  let count := fun (s : Finset (Fin k)) => (⟨s.card, numHits_lt s⟩ : Fin (k + 1))
  rw [← Finset.sum_fiberwise Finset.univ count (fun s => c (count s) * w s)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr
  · ext s
    simp [count, Fin.ext_iff]
  · intro s hs
    rw [Finset.mem_filter] at hs
    rw [show count s = j from Fin.ext hs.2]

private theorem masked_prod {d k : ℕ} (f g : Local d → Local d → ℂ)
    (s : Finset (Fin k)) (u v : Word d k) :
    masked f g s u v = ∏ i, if i ∈ s then f (u i) (v i) else g (u i) (v i) := by
  have he : Finset.univ.filter (fun i => i ∈ s) = s := by ext i; simp
  rw [Finset.prod_ite, ← Finset.compl_filter, he]
  rfl

private theorem masked_gram {d k : ℕ} (hd : 0 < d) (s : Finset (Fin k)) (u v : Word d k) :
    (∑ b : Word d k, conj (masked (block true) (block false) s b u) *
       masked (block true) (block false) s b v) = masked (block true) (block false) s u v := by
  let B := fun (i : Fin k) => @block d (decide (i ∈ s))
  have he (x y : Word d k) : masked (block true) (block false) s x y = ∏ i, B i (x i) (y i) := by
    rw [masked_prod]
    exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [B, h]
  calc
    _ = ∑ b : Word d k, ∏ i, conj (B i (b i) (u i)) * B i (b i) (v i) := by
      simp only [he, map_prod, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Local d, conj (B i b (u i)) * B i b (v i) :=
      (Fintype.prod_sum (fun i b => conj (B i b (u i)) * B i b (v i))).symm
    _ = _ := by simp only [he, B, block_gram hd]

private theorem block_cross {d : ℕ} (hd : 0 < d) (a b : Bool) (h : a ≠ b) (u v : Local d) :
    ∑ z : Local d, conj (block a z u) * block b z v = 0 := by
  cases a <;> cases b <;> simp at h
  · simp only [block, Bool.false_eq_true, ite_false, ite_true, miss, map_sub, conj_unit, conj_hit,
      sub_mul, Finset.sum_sub_distrib, hit_gram hd]
    simp [unitEntry]
  · simp only [block, Bool.false_eq_true, ite_false, ite_true, miss, conj_hit,
      mul_sub, Finset.sum_sub_distrib, hit_gram hd]
    simp [unitEntry, hit_symm v u]

/-- The product projectors indexed by different hit masks are orthogonal. -/
theorem spectralProjectors_orthogonal {d k : ℕ} (hd : 0 < d) (s t : Finset (Fin k))
    (h : s ≠ t) (u v : Word d k) :
    ∑ z : Word d k, conj (masked (block true) (block false) s z u) *
      masked (block true) (block false) t z v = 0 := by
  let B := fun (r : Finset (Fin k)) (i : Fin k) => @block d (decide (i ∈ r))
  have he (r : Finset (Fin k)) (x y : Word d k) :
      masked (block true) (block false) r x y = ∏ i, B r i (x i) (y i) := by
    rw [masked_prod]
    exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ r <;> simp [B, hi]
  simp only [he, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (z : Local d) => conj (B s i z (u i)) * B t i z (v i))]
  have hdifferent : ∃ i : Fin k, decide (i ∈ s) ≠ decide (i ∈ t) := by
    by_contra hn
    push Not at hn
    apply h
    ext i
    cases hs : decide (i ∈ s) <;> cases ht : decide (i ∈ t) <;> simp_all
  obtain ⟨i, hi⟩ := hdifferent
  exact Finset.prod_eq_zero (Finset.mem_univ i) (block_cross hd _ _ hi (u i) (v i))

theorem weight_nonneg {d k : ℕ} (hd : 0 < d) (X : Op d k) (s : Finset (Fin k)) :
    0 ≤ weight X s := by
  let A : Matrix (Word d k) (Word d k) ℂ := masked (block true) (block false) s
  have h := (Matrix.posSemidef_conjTranspose_mul_self A).dotProduct_mulVec_nonneg (vector X)
  have e (u v : Word d k) : (A.conjTranspose * A) u v = masked (block true) (block false) s u v := by
    rw [Matrix.mul_apply]
    exact masked_gram hd s u v
  apply (Complex.nonneg_iff.mp ?_).1
  simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, starRingEnd_apply, form, Finset.mul_sum, e] using h

theorem profile_nonneg {d k : ℕ} (hd : 0 < d) (X : Op d k) (j : Fin (k + 1)) :
    0 ≤ profile X j := Finset.sum_nonneg fun s _ => weight_nonneg hd X s

theorem q_spectral {d k : ℕ} (hd : 0 < d) (α : ℝ) (X : Op d k) :
    qWord α X = ∑ s : Finset (Fin k), (1 + d * α) ^ s.card * weight X s := by
  have h := congrArg Complex.re (form_Q α X)
  simp_rw [block_decomposition hd, form_expansion, Complex.ofReal_re, Complex.re_sum,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero] at h
  exact h.symm

theorem q_grouped {d k : ℕ} (hd : 0 < d) (α : ℝ) (X : Op d k) :
    qWord α X = ∑ j : Fin (k + 1), (1 + d * α) ^ j.val * profile X j := by
  rw [q_spectral hd]
  exact sum_by_hits (weight X) (fun j => (1 + d * α) ^ j.val)

theorem undistillable_words {d k : ℕ} {α : ℝ} :
    IsUndistillable d k α ↔ ∀ X : Op d k, X.rank ≤ 2 → 0 ≤ qWord α X := by
  constructor
  · intro h X hr
    let e := wordIndex d k
    have h' := h (X.submatrix e.symm e.symm) (by rwa [Matrix.rank_submatrix])
    have he : (X.submatrix e.symm e.symm).submatrix e e = X := by ext i j; simp [e]
    change 0 ≤ qWord α ((X.submatrix e.symm e.symm).submatrix e e) at h'
    rwa [he] at h'
  · intro h X hr
    exact h (X.submatrix (wordIndex d k) (wordIndex d k)) (by rwa [Matrix.rank_submatrix])

section Compression

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

def leftSlice (a : κ → ℂ) : Matrix ι (ι × κ) ℂ :=
  fun i p => if i = p.1 then conj (a p.2) else 0

def rightSlice (b : κ → ℂ) : Matrix (ι × κ) ι ℂ :=
  fun p j => if p.1 = j then b p.2 else 0

def compress (X : Matrix (ι × κ) (ι × κ) ℂ) (a b : κ → ℂ) : Matrix ι ι ℂ :=
  leftSlice a * X * rightSlice b

theorem compress_rank (X : Matrix (ι × κ) (ι × κ) ℂ) (a b : κ → ℂ) :
    (compress X a b).rank ≤ X.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem compress_apply (X : Matrix (ι × κ) (ι × κ) ℂ) (a b : κ → ℂ) (i j : ι) :
    compress X a b i j = ∑ p : κ × κ, conj (a p.1) * b p.2 * X (i, p.1) (j, p.2) := by
  have hl (p : ι × κ) : (leftSlice a * X : Matrix ι (ι × κ) ℂ) i p =
      ∑ q : κ, conj (a q) * X (i, q) p := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i]
    · simp [leftSlice]
    · intro r hr
      simp [leftSlice, Ne.symm hr]
  rw [compress, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single j]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [hl, rightSlice, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro r hr
    simp [rightSlice, hr]

/-- Matrix vectorization in row/column pair coordinates. -/
def pairVector {τ : Type*} (X : Matrix τ τ ℂ) (p : τ × τ) : ℂ := X p.1 p.2

def productVector {τ : Type*} (a b : τ → ℂ) (p : τ × τ) : ℂ := a p.1 * conj (b p.2)

def rankOne {τ : Type*} (v : τ → ℂ) (p q : τ) : ℂ := v p * conj (v q)

def tensorForm (X : Matrix (ι × κ) (ι × κ) ℂ)
    (A : ι × ι → ι × ι → ℂ) (B : κ × κ → κ × κ → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ p : κ × κ, ∑ q : κ × κ,
    conj (X (i.1, p.1) (i.2, p.2)) * ((A i j * B p q) * X (j.1, q.1) (j.2, q.2))

theorem tensorForm_product (X : Matrix (ι × κ) (ι × κ) ℂ)
    (A : ι × ι → ι × ι → ℂ) (a b : κ → ℂ) :
    tensorForm X A (rankOne (productVector a b)) = form (pairVector (compress X a b)) A := by
  unfold tensorForm form pairVector
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [compress_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  simp [rankOne, productVector]
  ring

/-- A finite sum of Gaussian-complex product-vector projectors with nonnegative weights. -/
def productFrame {τ f : Type*} [Fintype f]
    (w : f → ℝ) (a b : f → τ → ℂ) (p q : τ × τ) : ℂ :=
  ∑ l, (w l : ℂ) * rankOne (productVector (a l) (b l)) p q

theorem tensorForm_frame {f : Type*} [Fintype f] (X : Matrix (ι × κ) (ι × κ) ℂ)
    (A : ι × ι → ι × ι → ℂ) (w : f → ℝ) (a b : f → κ → ℂ) :
    tensorForm X A (productFrame w a b) = ∑ l, (w l : ℂ) * form (pairVector (compress X (a l) (b l))) A := by
  simp_rw [← tensorForm_product]
  unfold tensorForm productFrame
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ j, ∑ p : κ × κ, ∑ q : κ × κ, ∑ l,
        (w l : ℂ) * (conj (X (i.1, p.1) (i.2, p.2)) *
          ((A i j * rankOne (productVector (a l) (b l)) p q) * X (j.1, q.1) (j.2, q.2))) := by
      repeat' (apply Finset.sum_congr rfl; intro _ _)
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
      conv_rhs =>
        rw [Finset.sum_comm]
        enter [2, i]
        rw [Finset.sum_comm]
        enter [2, j]
        rw [Finset.sum_comm]
        enter [2, p]
        rw [Finset.sum_comm]

theorem tensorForm_frame_nonneg {f : Type*} [Fintype f]
    (A : ι × ι → ι × ι → ℂ) (w : f → ℝ) (a b : f → κ → ℂ)
    (hw : ∀ l, 0 ≤ w l) (hA : ∀ Y : Matrix ι ι ℂ, Y.rank ≤ 2 → 0 ≤ (form (pairVector Y) A).re)
    (X : Matrix (ι × κ) (ι × κ) ℂ) (hX : X.rank ≤ 2) :
    0 ≤ (tensorForm X A (productFrame w a b)).re := by
  rw [tensorForm_frame]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hw l) (hA _ ((compress_rank X _ _).trans hX))

end Compression

def unitVector {τ : Type*} [DecidableEq τ] (i x : τ) : ℂ := if x = i then 1 else 0

private theorem conj_unitVector {τ : Type*} [DecidableEq τ] (i x : τ) :
    conj (unitVector i x) = unitVector i x := by
  unfold unitVector
  split <;> simp

private def pairUnit {τ : Type*} [DecidableEq τ] (i j : τ) (p : τ × τ) : ℂ :=
  if p = (i, j) then 1 else 0

private theorem pairUnit_mul {τ : Type*} [DecidableEq τ] (i j : τ) (p : τ × τ) :
    unitVector i p.1 * unitVector j p.2 = pairUnit i j p := by
  rcases p with ⟨x, y⟩
  by_cases hx : x = i <;> by_cases hy : y = j <;> simp [unitVector, pairUnit, hx, hy]

theorem unit_frame {τ : Type*} [Fintype τ] [DecidableEq τ] (p q : τ × τ) :
    productFrame (fun _ : τ × τ => 1) (fun l => unitVector l.1) (fun l => unitVector l.2) p q =
      (if p = q then 1 else 0) := by
  simp only [productFrame, Complex.ofReal_one, one_mul, rankOne, productVector, conj_unitVector,
    pairUnit_mul]
  simp [pairUnit]

private def phase (l : Fin 4) : ℂ := ![1, -1, Complex.I, -Complex.I] l

private def phaseLeft {d : ℕ} (i j : Fin d) (l : Fin 4) (x : Fin d) : ℂ :=
  unitVector i x + phase l * unitVector j x

private def phaseRight {d : ℕ} (i j : Fin d) (l : Fin 4) (x : Fin d) : ℂ :=
  unitVector i x - phase l * unitVector j x

private theorem phase_sum {d : ℕ} (i j : Fin d) (p q : Local d) :
    ∑ l : Fin 4, rankOne (productVector (phaseLeft i j l) (phaseRight i j l)) p q =
      4 * ((pairUnit i i p - pairUnit j j p) * (pairUnit i i q - pairUnit j j q) +
        pairUnit i j p * pairUnit i j q + pairUnit j i p * pairUnit j i q) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, phaseLeft, phaseRight, phase, rankOne,
    productVector, Matrix.cons_val_zero, Matrix.cons_val_succ, map_mul, map_add, map_sub,
    map_neg, map_one, Complex.conj_I, conj_unitVector, starRingEnd_self_apply, one_mul,
    add_zero]
  simp only [← pairUnit_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem sum_oneDiag {d : ℕ} (p : Local d) :
    ∑ i : Fin d, pairUnit i i p = diagonal p := by
  rw [Fintype.sum_eq_single p.1]
  · simp [pairUnit, diagonal, Prod.ext_iff, eq_comm]
  · intro j hj
    simp [pairUnit, Prod.ext_iff, Ne.symm hj]

private theorem sum_twoDiag {d : ℕ} (p q : Local d) :
    ∑ i : Fin d, pairUnit i i p * pairUnit i i q = diagonal p * unitEntry p q := by
  rw [Fintype.sum_eq_single p.1]
  · rcases p with ⟨x, y⟩
    by_cases h : x = y
    · subst y
      simp [pairUnit, diagonal, unitEntry, eq_comm]
    · simp [pairUnit, diagonal, Ne.symm h, h]
  · intro j hj
    simp [pairUnit, Prod.ext_iff, Ne.symm hj]

private theorem sum_diag_difference {d : ℕ} (p q : Local d) :
    ∑ i : Fin d, ∑ j : Fin d, (pairUnit i i p - pairUnit j j p) *
      (pairUnit i i q - pairUnit j j q) =
      2 * (d : ℂ) * (diagonal p * unitEntry p q) - 2 * phi p q := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_oneDiag, sum_twoDiag,
    phi_diagonal]
  simp only [← Finset.sum_mul, sum_oneDiag, ← Finset.mul_sum, sum_oneDiag]
  ring

private theorem sum_offDiag {d : ℕ} (p q : Local d) :
    ∑ i : Fin d, ∑ j : Fin d, (if i = j then 0 else pairUnit i j p * pairUnit i j q) =
      unitEntry p q - diagonal p * unitEntry p q := by
  rw [← Fintype.sum_prod_type (fun r : Local d =>
    if r.1 = r.2 then 0 else pairUnit r.1 r.2 p * pairUnit r.1 r.2 q)]
  rw [Fintype.sum_eq_single p]
  · by_cases he : p = q
    · subst q
      by_cases ht : p.1 = p.2 <;> simp [pairUnit, unitEntry, diagonal, ht]
    · simp [pairUnit, unitEntry, he, Ne.symm he]
  · intro r hr
    simp [pairUnit, Ne.symm hr]

/-- Indices for the four-phase frame and the off-diagonal coordinate projectors. -/
abbrev MissFrame (d : ℕ) := (Fin d × Fin d × Fin 4) ⊕ (Fin d × Fin d)

noncomputable def missWeight (d : ℕ) : MissFrame d → ℝ
  | .inl _ => 1 / (8 * d)
  | .inr _ => (d - 1 : ℝ) / d

def missLeft {d : ℕ} : MissFrame d → Fin d → ℂ
  | .inl (i, j, l) => if i = j then 0 else phaseLeft i j l
  | .inr (i, j) => if i = j then 0 else unitVector i

def missRight {d : ℕ} : MissFrame d → Fin d → ℂ
  | .inl (i, j, l) => phaseRight i j l
  | .inr (_, j) => unitVector j

theorem missWeight_nonneg {d : ℕ} (hd : 0 < d) (l : MissFrame d) : 0 ≤ missWeight d l := by
  cases l
  · unfold missWeight
    positivity
  · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) (Nat.cast_nonneg _)

private theorem phase_pair_aggregate {d : ℕ} (p q : Local d) :
    (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else
        ∑ l : Fin 4, rankOne (productVector (phaseLeft i j l) (phaseRight i j l)) p q) =
      4 * (2 * (d : ℂ) * (diagonal p * unitEntry p q) - 2 * phi p q +
        2 * (unitEntry p q - diagonal p * unitEntry p q)) := by
  have hs (i j : Fin d) :
      (if i = j then 0 else ∑ l : Fin 4, rankOne (productVector (phaseLeft i j l) (phaseRight i j l)) p q) =
        4 * ((pairUnit i i p - pairUnit j j p) * (pairUnit i i q - pairUnit j j q) +
        (if i = j then 0 else pairUnit i j p * pairUnit i j q) +
        (if j = i then 0 else pairUnit j i p * pairUnit j i q)) := by
    by_cases h : i = j
    · subst j; simp
    · simp [h, Ne.symm h, phase_sum]
  simp_rw [hs, ← Finset.mul_sum, Finset.sum_add_distrib, sum_diag_difference, sum_offDiag]
  have hswap := Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))
    (t := Finset.univ) (f := fun i j : Fin d => if j = i then 0 else pairUnit j i p * pairUnit j i q)
  rw [hswap, sum_offDiag]
  ring

theorem miss_frame {d : ℕ} (hd : 0 < d) (p q : Local d) :
    productFrame (missWeight d) missLeft missRight p q = miss p q := by
  classical
  unfold productFrame
  rw [Fintype.sum_sum_type]
  simp only [missWeight, Fintype.sum_prod_type, ← Finset.mul_sum]
  have hf (i j : Fin d) (l : Fin 4) :
      rankOne (productVector (missLeft (.inl (i, j, l))) (missRight (.inl (i, j, l)))) p q =
        if i = j then 0 else rankOne (productVector (phaseLeft i j l) (phaseRight i j l)) p q := by
    by_cases h : i = j <;> simp [missLeft, missRight, h, rankOne, productVector]
  have hg (i j : Fin d) :
      rankOne (productVector (missLeft (.inr (i, j))) (missRight (.inr (i, j)))) p q =
        if i = j then 0 else pairUnit i j p * pairUnit i j q := by
    by_cases h : i = j <;> simp [missLeft, missRight, h, rankOne, productVector, conj_unitVector, pairUnit_mul, pairUnit]
  have hh (i j : Fin d) :
      (∑ l : Fin 4, if i = j then 0 else rankOne (productVector (phaseLeft i j l) (phaseRight i j l)) p q) =
        if i = j then 0 else ∑ l : Fin 4, rankOne (productVector (phaseLeft i j l) (phaseRight i j l)) p q := by
    by_cases h : i = j <;> simp [h]
  simp_rw [hf, hg, hh, phase_pair_aggregate, sum_offDiag]
  have h : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast, miss, hit]
  field_simp; ring

abbrev TailFrame (d : ℕ) := MissFrame d ⊕ Local d

noncomputable def tailWeight {d : ℕ} (isMiss : Bool) : TailFrame d → ℝ
  | .inl l => if isMiss then missWeight d l else 0
  | .inr _ => if isMiss then 0 else 1

def tailLeft {d : ℕ} : TailFrame d → Fin d → ℂ
  | .inl l => missLeft l
  | .inr l => unitVector l.1

def tailRight {d : ℕ} : TailFrame d → Fin d → ℂ
  | .inl l => missRight l
  | .inr l => unitVector l.2

noncomputable def tailKernel {d : ℕ} (isMiss : Bool) (p q : Local d) : ℂ :=
  if isMiss then miss p q else unitEntry p q

theorem tailWeight_nonneg {d : ℕ} (hd : 0 < d) (b : Bool) (l : TailFrame d) :
    0 ≤ tailWeight b l := by
  cases b <;> cases l <;> simp [tailWeight, missWeight_nonneg hd]

theorem tail_frame {d : ℕ} (hd : 0 < d) (b : Bool) (p q : Local d) :
    productFrame (tailWeight b) tailLeft tailRight p q = tailKernel b p q := by
  unfold productFrame
  rw [Fintype.sum_sum_type]
  cases b
  · simpa [tailWeight, tailLeft, tailRight, tailKernel, unitEntry, productFrame] using unit_frame p q
  · simpa [tailWeight, tailLeft, tailRight, tailKernel, productFrame] using miss_frame hd p q

theorem tail_tensor_frame {d n : ℕ} (hd : 0 < d) (B : Fin n → Bool) (p q : Index d n × Index d n) :
    ∏ i, tailKernel (B i) (p.1 i, p.2 i) (q.1 i, q.2 i) =
      productFrame (fun l : Fin n → TailFrame d => ∏ i, tailWeight (B i) (l i))
        (fun l x => ∏ i, tailLeft (l i) (x i)) (fun l x => ∏ i, tailRight (l i) (x i)) p q := by
  simp_rw [← tail_frame hd]
  unfold productFrame
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [rankOne, productVector, map_mul, map_prod, starRingEnd_self_apply, Complex.ofReal_prod,
    Finset.prod_mul_distrib]

/-- Split any ordered set of copies into active and auxiliary positions. -/
def splitWords {m n k : ℕ} (A : (Fin m ⊕ Fin n) ≃ Fin k) (τ : Type*) :
    ((Fin m → τ) × (Fin n → τ)) ≃ (Fin k → τ) :=
  (Equiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => τ)).symm.trans (Equiv.piCongrLeft' (fun _ => τ) A)

@[simp] theorem splitWords_left {m n k : ℕ} (A : (Fin m ⊕ Fin n) ≃ Fin k)
    {τ : Type*} (x : (Fin m → τ) × (Fin n → τ)) (i : Fin m) : splitWords A τ x (A (.inl i)) = x.1 i := by
  simp [splitWords]

@[simp] theorem splitWords_right {m n k : ℕ} (A : (Fin m ⊕ Fin n) ≃ Fin k)
    {τ : Type*} (x : (Fin m → τ) × (Fin n → τ)) (i : Fin n) : splitWords A τ x (A (.inr i)) = x.2 i := by
  simp [splitWords]

def unzip {d k : ℕ} : Word d k ≃ Index d k × Index d k :=
  Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin d) (fun _ => Fin d)

def wordPair {d k : ℕ} (p : Index d k × Index d k) : Word d k := fun i => (p.1 i, p.2 i)

private theorem form_pairVector {d k : ℕ} (X : Op d k) (K : Word d k → Word d k → ℂ) :
    form (vector X) K = form (pairVector X) (fun p q => K (wordPair p) (wordPair q)) := by
  unfold form
  rw [← (unzip (d := d) (k := k)).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  rw [← (unzip (d := d) (k := k)).symm.sum_comp]
  rfl

private def splitLocal {d m n k : ℕ} (A : (Fin m ⊕ Fin n) ≃ Fin k) :
    ((Index d m × Index d m) × (Index d n × Index d n)) ≃ Word d k :=
  (Equiv.prodProdProdComm (Index d m) (Index d m) (Index d n) (Index d n)).trans
    ((Equiv.prodCongr (splitWords A (Fin d)) (splitWords A (Fin d))).trans unzip.symm)

theorem tensorForm_split {d m n k : ℕ} (A : (Fin m ⊕ Fin n) ≃ Fin k) (X : Op d k)
    (F : Fin m → Local d → Local d → ℂ) (G : Fin n → Local d → Local d → ℂ) :
    form (vector X) (fun p q => ∏ i, Sum.elim F G (A.symm i) (p i) (q i)) =
      tensorForm (X.submatrix (splitWords A (Fin d)) (splitWords A (Fin d)))
        (fun p q => ∏ i, F i (wordPair p i) (wordPair q i))
        (fun p q => ∏ j, G j (wordPair p j) (wordPair q j)) := by
  unfold form
  rw [← (splitLocal A (d := d)).sum_comp]
  simp_rw [← (splitLocal A (d := d)).sum_comp]
  let term (x y : (Index d m × Index d m) × (Index d n × Index d n)) :=
    conj (vector X (splitLocal A x)) * ((∏ i,
      Sum.elim F G (A.symm i) (splitLocal A x i) (splitLocal A y i)) * vector X (splitLocal A y))
  change (∑ x, ∑ y, term x y) = _
  rw [Fintype.sum_prod_type (fun x => ∑ y, term x y)]
  simp_rw [Fintype.sum_prod_type (fun y => term _ y)]
  unfold tensorForm
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [term]
  have same (x y : (Index d m × Index d m) × (Index d n × Index d n)) :
      (∏ z, Sum.elim F G (A.symm z) (splitLocal A x z) (splitLocal A y z)) =
        (∏ a, F a (wordPair x.1 a) (wordPair y.1 a)) * (∏ b, G b (wordPair x.2 b) (wordPair y.2 b)) := by
    rw [← A.prod_comp, Fintype.prod_sum_type]
    simp [splitLocal, unzip, wordPair]
  rw [same]
  rfl

def activeKernel {d : ℕ} (α : ℝ) (p q : Local d) : ℂ := (α : ℂ) * phi p q + unitEntry p q

/-- Positivity after any choice of active copies, miss projectors and identities. -/
theorem lift_nonneg {d m n k : ℕ} (hd : 0 < d) (A : (Fin m ⊕ Fin n) ≃ Fin k)
    (B : Fin n → Bool) {α : ℝ} (h : IsUndistillable d m α) (X : Op d k) (hX : X.rank ≤ 2) :
    0 ≤ (form (vector X) (fun p q => ∏ i,
      Sum.elim (fun _ => activeKernel α) (fun j => tailKernel (B j)) (A.symm i) (p i) (q i))).re := by
  rw [tensorForm_split]
  have frame : (fun p q : Index d n × Index d n => ∏ i, tailKernel (B i) (wordPair p i) (wordPair q i)) =
      productFrame (fun l : Fin n → TailFrame d => ∏ i, tailWeight (B i) (l i))
        (fun l x => ∏ i, tailLeft (l i) (x i)) (fun l x => ∏ i, tailRight (l i) (x i)) := by
    funext p q
    exact tail_tensor_frame hd B p q
  rw [frame]
  apply tensorForm_frame_nonneg
  · exact fun l => Finset.prod_nonneg fun i _ => tailWeight_nonneg hd (B i) (l i)
  · intro Y hY
    rw [← form_pairVector Y (fun p q => ∏ i : Fin m, activeKernel α (p i) (q i))]
    have equal := congrArg Complex.re (form_Q α Y)
    rw [Complex.ofReal_re] at equal
    change (form (vector Y) (fun p q => ∏ i, activeKernel α (p i) (q i))).re = _ at equal
    rw [equal]
    exact undistillable_words.mp h Y hY
  · rwa [Matrix.rank_submatrix]

def tensorCoeff {k : ℕ} (a b : Fin k → ℝ) (s : Finset (Fin k)) : ℝ :=
  (∏ i ∈ s, a i) * (∏ i ∈ sᶜ, b i)

theorem tensorCoeff_form {d k : ℕ} (X : Op d k) (a b : Fin k → ℝ) :
    (form (vector X) (fun (p q : Word d k) => Finset.univ.prod (fun i : Fin k =>
      (a i : ℂ) * @hit d (p i) (q i) + (b i : ℂ) * @miss d (p i) (q i)))).re =
        ∑ s : Finset (Fin k), tensorCoeff a b s * weight X s := by
  have expand (p q : Word d k) :
      (Finset.univ.prod (fun i : Fin k => (a i : ℂ) * @hit d (p i) (q i) + (b i : ℂ) * @miss d (p i) (q i))) =
        ∑ s : Finset (Fin k), (tensorCoeff a b s : ℂ) * masked (block true) (block false) s p q := by
    rw [Fintype.prod_add]
    apply Finset.sum_congr rfl
    intro s _
    simp only [tensorCoeff, masked, Finset.prod_mul_distrib, Complex.ofReal_mul, Complex.ofReal_prod, block,
      ite_true, Bool.false_eq_true, ite_false]
    ring
  simp_rw [expand, form, Finset.sum_mul, Finset.mul_sum]
  let term := fun (p q : Word d k) (s : Finset (Fin k)) =>
    (tensorCoeff a b s : ℂ) * (conj (vector X p) * (masked (block true) (block false) s p q * vector X q))
  have changeSum :
      (∑ p, ∑ q, ∑ s, conj (vector X p) * ((tensorCoeff a b s : ℂ) *
        masked (block true) (block false) s p q * vector X q)) = ∑ s, ∑ p, ∑ q, term p q s := by
    calc
      _ = ∑ p, ∑ q, ∑ s, term p q s := Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => by unfold term; ring
      _ = ∑ p, ∑ s, ∑ q, term p q s := Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [changeSum]
  simp only [weight, form, term, ← Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- Site allocation and parameter of one compression row of a finite certificate. -/
structure LiftRow (k : ℕ) where
  active : ℕ
  auxiliary : ℕ
  sites : (Fin active ⊕ Fin auxiliary) ≃ Fin k
  isMiss : Fin auxiliary → Bool
  parameter : ℝ

def LiftRow.coeff {k : ℕ} (r : LiftRow k) (d : ℕ) : Finset (Fin k) → ℝ :=
  tensorCoeff (fun i => Sum.elim (fun _ => 1 + d * r.parameter)
    (fun j => if r.isMiss j then 0 else 1) (r.sites.symm i)) (fun _ => 1)

theorem LiftRow.nonneg {d k : ℕ} (hd : 0 < d) (r : LiftRow k)
    (h : IsUndistillable d r.active r.parameter) (X : Op d k) (hX : X.rank ≤ 2) :
    0 ≤ ∑ s : Finset (Fin k), r.coeff d s * weight X s := by
  unfold LiftRow.coeff
  rw [← tensorCoeff_form]
  convert lift_nonneg hd r.sites r.isMiss h X hX using 1
  congr 1
  apply congrArg (form (vector X))
  funext p q
  apply Finset.prod_congr rfl
  intro i _
  cases hi : r.sites.symm i with
  | inl j =>
    simpa [hi, activeKernel, block] using (block_decomposition hd r.parameter (p i) (q i)).symm
  | inr j =>
    cases hj : r.isMiss j <;> simp [hj, tailKernel, miss]

/-- Certification in the exact-hit coordinates, with a nonnegative residual on every mask. -/
theorem prove_of_rows {d k : ℕ} {f : Type*} [Fintype f] (hd : 0 < d) (α : ℝ)
    (rows : f → LiftRow k) (mul : f → ℝ) (residual : Finset (Fin k) → ℝ)
    (endpoint : ∀ i, IsUndistillable d (rows i).active (rows i).parameter)
    (nonnegative : ∀ i, 0 ≤ mul i) (resNonneg : ∀ s, 0 ≤ residual s)
    (exactCoeff : ∀ s, (1 + d * α) ^ s.card = residual s + ∑ i, mul i * (rows i).coeff d s) :
    IsUndistillable d k α := by
  apply undistillable_words.mpr
  intro X hX
  rw [q_spectral hd]
  simp_rw [exactCoeff, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [add_comm]
  apply add_nonneg _ (Finset.sum_nonneg fun s _ => mul_nonneg (resNonneg s) (weight_nonneg hd X s))
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun i _ => ?_
  simpa only [mul_assoc, ← Finset.mul_sum] using
    mul_nonneg (nonnegative i) ((rows i).nonneg hd (endpoint i) X hX)

/-- The coefficient for a fixed active set and a fixed identity set. -/
def fixedCoeff {k : ℕ} {R : Type*} [MonoidWithZero R] (x : R) (A J s : Finset (Fin k)) : R :=
  if s ⊆ A ∪ J then x ^ (s ∩ A).card else 0

private theorem fixedCoeff_prod {k : ℕ} (x : ℝ) (A J s : Finset (Fin k)) :
    (∏ i ∈ s, if i ∈ A then x else if i ∈ J then 1 else 0) = fixedCoeff x A J s := by
  classical
  by_cases h : s ⊆ A ∪ J
  · rw [fixedCoeff, ite_eq_left h]
    have same (i : Fin k) (hi : i ∈ s) :
        (if i ∈ A then x else if i ∈ J then 1 else 0) = if i ∈ A then x else 1 := by
      obtain hA | hJ := Finset.mem_union.mp (h hi) <;> simp [*]
    rw [Finset.prod_congr rfl same, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
  · rw [fixedCoeff, ite_eq_right h]
    rw [Finset.subset_iff] at h
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    have hnA : i ∉ A := fun e => hn (Finset.mem_union_left _ e)
    have hnJ : i ∉ J := fun e => hn (Finset.mem_union_right _ e)
    exact Finset.prod_eq_zero hi (by simp [hnA, hnJ])

theorem fixedRow_nonneg {d k m : ℕ} (hd : 0 < d) (A J : Finset (Fin k)) (hA : A.card = m)
    {α : ℝ} (h : IsUndistillable d m α) (X : Op d k) (hX : X.rank ≤ 2) :
    0 ≤ ∑ s : Finset (Fin k), fixedCoeff (1 + d * α) A J s * weight X s := by
  classical
  let eA : Fin m ≃ A := Fintype.equivOfCardEq (by simp [hA])
  let eC : Fin Aᶜ.card ≃ {i : Fin k // i ∉ A} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Fintype.card_coe Aᶜ]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun i => Finset.mem_compl))
  let sites := (Equiv.sumCongr eA eC).trans (Equiv.sumCompl (· ∈ A))
  let r : LiftRow k := ⟨m, Aᶜ.card, sites, fun j => decide ((eC j).1 ∉ J), α⟩
  have er (i : Fin k) : Sum.elim (fun _ => 1 + d * α) (fun j =>
      if r.isMiss j then 0 else 1) (r.sites.symm i) =
        if i ∈ A then 1 + d * α else if i ∈ J then 1 else 0 := by
    by_cases hi : i ∈ A
    · simp [r, sites, Equiv.sumCompl_symm_apply_of_pos hi, hi]
    · simp [r, sites, Equiv.sumCompl_symm_apply_of_neg hi, hi]
  have hc (s : Finset (Fin k)) : r.coeff d s = fixedCoeff (1 + d * α) A J s := by
    unfold LiftRow.coeff tensorCoeff
    rw [Finset.prod_const_one, mul_one]
    change (∏ i ∈ s, Sum.elim (fun _ => 1 + d * α) (fun j =>
      if r.isMiss j then 0 else 1) (r.sites.symm i)) = _
    simp_rw [er]
    exact fixedCoeff_prod (1 + d * α) A J s
  simpa only [hc] using r.nonneg hd h X hX

def rowSumCoeff {k : ℕ} {R : Type*} [Semiring R] (m l : ℕ) (x : R) (s : Finset (Fin k)) : R :=
  ∑ A : Finset (Fin k), ∑ J : Finset (Fin k),
    if A.card = m ∧ J.card = l ∧ Disjoint A J then fixedCoeff x A J s else 0

theorem map_rowSumCoeff {k : ℕ} {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (m l : ℕ) (x : R) (s : Finset (Fin k)) : f (rowSumCoeff m l x s) = rowSumCoeff m l (f x) s := by
  simp [rowSumCoeff, fixedCoeff, apply_ite]

/-- Enumerate only admissible placements when evaluating a finite certificate. -/
theorem rowSumCoeff_sparse {k : ℕ} {R : Type*} [Semiring R] (m l : ℕ) (x : R) (s : Finset (Fin k)) :
    rowSumCoeff m l x s = ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
      ∑ J ∈ Aᶜ.powersetCard l, fixedCoeff x A J s := by
  have outer : (Finset.univ : Finset (Finset (Fin k))).filter (fun A => A.card = m) =
      (Finset.univ : Finset (Fin k)).powersetCard m := by
    ext A
    simp [Finset.mem_powersetCard]
  rw [rowSumCoeff, ← outer, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hm : A.card = m
  · have inner : (Finset.univ : Finset (Finset (Fin k))).filter (fun J => J.card = l ∧ Disjoint A J) =
        Aᶜ.powersetCard l := by
      ext J
      simp [Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left, and_comm]
    simp only [hm, true_and, ite_true, ← inner, Finset.sum_filter]
  · simp [hm]

theorem rowSum_nonneg {d k m l : ℕ} (hd : 0 < d) {α : ℝ} (h : IsUndistillable d m α)
    (X : Op d k) (hX : X.rank ≤ 2) :
    0 ≤ ∑ s : Finset (Fin k), rowSumCoeff m l (1 + d * α) s * weight X s := by
  classical
  simp_rw [rowSumCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun J _ => ?_
  by_cases hc : A.card = m ∧ J.card = l ∧ Disjoint A J
  · simpa only [ite_eq_left hc] using fixedRow_nonneg hd A J hc.1 h X hX
  · simp [hc]

private theorem rowSumCoeff_map {k : ℕ} {R : Type*} [Semiring R] (m l : ℕ) (x : R)
    (s : Finset (Fin k)) (p : Equiv.Perm (Fin k)) :
    rowSumCoeff m l x (s.map p.toEmbedding) = rowSumCoeff m l x s := by
  unfold rowSumCoeff
  rw [← p.finsetCongr.sum_comp]
  apply Finset.sum_congr rfl
  intro A _
  rw [← p.finsetCongr.sum_comp]
  apply Finset.sum_congr rfl
  intro J _
  simp only [Equiv.finsetCongr_apply, Finset.card_map, Finset.disjoint_map, fixedCoeff,
    ← Finset.map_union, ← Finset.map_inter, Finset.map_subset_map]

theorem subsystem_perm_map_exists {k : ℕ} (s t : Finset (Fin k)) (h : s.card = t.card) :
    ∃ p : Equiv.Perm (Fin k), s.map p.toEmbedding = t := by
  classical
  let g := s.equivOfCardEq (t := t) h
  let gs : (↥sᶜ) ≃ {i : Fin k // i ∉ s} := Equiv.subtypeEquivRight (fun i => Finset.mem_compl)
  let gt : (↥tᶜ) ≃ {i : Fin k // i ∉ t} := Equiv.subtypeEquivRight (fun i => Finset.mem_compl)
  let gc := (gs.symm.trans ((sᶜ).equivOfCardEq (t := tᶜ) (by rw [Finset.card_compl, Finset.card_compl, h]))).trans gt
  let p : Equiv.Perm (Fin k) := Equiv.subtypeCongr g gc
  refine ⟨p, ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    change p j ∈ t
    simp [p, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hj]
  · intro hi
    let j := g.symm ⟨i, hi⟩
    refine Finset.mem_map.mpr ⟨j.val, j.property, ?_⟩
    change p j.val = i
    simp [p, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos j.property, j]

/-- The mask consisting of the first `j` copies. -/
def canonicalMask {k : ℕ} (j : Fin (k + 1)) : Finset (Fin k) :=
  Finset.univ.map (Fin.castLEEmb (Nat.le_of_lt_succ j.isLt))

@[simp] theorem canonicalMask_card {k : ℕ} (j : Fin (k + 1)) : (canonicalMask j).card = j.val := by
  simp [canonicalMask]

theorem rowSumCoeff_by_card {k : ℕ} {R : Type*} [Semiring R] (m l : ℕ) (x : R) (s : Finset (Fin k)) :
    rowSumCoeff m l x s = rowSumCoeff m l x (canonicalMask ⟨s.card, numHits_lt s⟩) := by
  obtain ⟨p, hp⟩ := subsystem_perm_map_exists s (canonicalMask ⟨s.card, numHits_lt s⟩) (by simp)
  exact (rowSumCoeff_map m l x s p).symm.trans (congrArg (rowSumCoeff m l x) hp)

/-- Every summed placement inequality acts on the grouped hit weights. -/
theorem rowSum_grouped_nonneg {d k m l : ℕ} (hd : 0 < d) {α : ℝ} (h : IsUndistillable d m α)
    (X : Op d k) (hX : X.rank ≤ 2) :
    0 ≤ ∑ j : Fin (k + 1), rowSumCoeff m l (1 + d * α) (canonicalMask j) * profile X j := by
  unfold profile
  rw [← sum_by_hits (weight X) (fun j => rowSumCoeff m l (1 + d * α) (canonicalMask j))]
  convert rowSum_nonneg (l := l) hd h X hX using 1
  exact Finset.sum_congr rfl fun s _ => by rw [← rowSumCoeff_by_card m l (1 + d * α) s]

theorem prove_of_grouped_rows {d k : ℕ} {f : Type*} [Fintype f] (hd : 0 < d) (α : ℝ)
    (active auxiliary : f → ℕ) (parameters mul : f → ℝ) (residual : Fin (k + 1) → ℝ)
    (endpoint : ∀ i, IsUndistillable d (active i) (parameters i))
    (nonnegative : ∀ i, 0 ≤ mul i) (resNonneg : ∀ j, 0 ≤ residual j)
    (exactCoeff : ∀ j : Fin (k + 1), (1 + d * α) ^ j.val = residual j +
      ∑ i, mul i * rowSumCoeff (active i) (auxiliary i) (1 + d * parameters i) (canonicalMask j)) :
    IsUndistillable d k α := by
  apply undistillable_words.mpr
  intro X hX
  rw [q_grouped hd]
  simp_rw [exactCoeff, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  apply add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (resNonneg j) (profile_nonneg hd X j))
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun i _ => ?_
  simpa only [mul_assoc, ← Finset.mul_sum] using
    mul_nonneg (nonnegative i) (rowSum_grouped_nonneg (l := auxiliary i) hd (endpoint i) X hX)

theorem prove_of_rational_grouped_rows {d k : ℕ} {f : Type*} [Fintype f] (hd : 0 < d) (α : ℚ)
    (active auxiliary : f → ℕ) (parameters mul : f → ℚ) (residual : Fin (k + 1) → ℚ)
    (endpoint : ∀ i, IsUndistillable d (active i) (parameters i : ℝ))
    (nonnegative : ∀ i, 0 ≤ mul i) (resNonneg : ∀ j, 0 ≤ residual j)
    (exactCoeff : ∀ j : Fin (k + 1), (1 + d * α) ^ j.val = residual j +
      ∑ i, mul i * rowSumCoeff (active i) (auxiliary i) (1 + d * parameters i) (canonicalMask j)) :
    IsUndistillable d k (α : ℝ) := by
  apply prove_of_grouped_rows hd (α : ℝ) active auxiliary (fun i => (parameters i : ℝ))
    (fun i => (mul i : ℝ)) (fun j => (residual j : ℝ)) endpoint
  · intro i
    exact_mod_cast nonnegative i
  · intro j
    exact_mod_cast resNonneg j
  · intro j
    have h := congrArg (Rat.castHom ℝ) (exactCoeff j)
    simpa only [map_add, map_pow, map_mul, map_sum, map_one, map_natCast, map_rowSumCoeff,
      Rat.coe_castHom] using h

end WernerStage4
namespace WernerStage4

private theorem splitLocal_project {d m n k : ℕ} (A : (Fin m ⊕ Fin n) ≃ Fin k)
    (x : (Index d m × Index d m) × (Index d n × Index d n)) :
    (splitWords A (Local d)).symm (splitLocal A x) = (wordPair x.1, wordPair x.2) := by
  rcases x with ⟨i, p⟩
  apply (splitWords A (Local d)).injective
  rw [Equiv.apply_symm_apply]
  funext j
  obtain ⟨j, rfl⟩ := A.surjective j
  cases j <;> simp [splitLocal, unzip, wordPair]

/-- Transport a general active kernel and auxiliary kernel along a site split. -/
theorem tensorForm_split_pullback {d m n k : ℕ} (A : (Fin m ⊕ Fin n) ≃ Fin k) (X : Op d k)
    (F : Word d m → Word d m → ℂ) (G : Word d n → Word d n → ℂ) :
    form (vector X) (fun u v =>
      let p := (splitWords A (Local d)).symm u
      let q := (splitWords A (Local d)).symm v
      F p.1 q.1 * G p.2 q.2) =
      tensorForm (X.submatrix (splitWords A (Fin d)) (splitWords A (Fin d)))
        (fun p q => F (wordPair p) (wordPair q)) (fun p q => G (wordPair p) (wordPair q)) := by
  unfold form
  rw [← (splitLocal A (d := d)).sum_comp]
  simp_rw [← (splitLocal A (d := d)).sum_comp]
  let term (x y : (Index d m × Index d m) × (Index d n × Index d n)) :=
    conj (vector X (splitLocal A x)) * ((F (wordPair x.1) (wordPair y.1) *
      G (wordPair x.2) (wordPair y.2)) * vector X (splitLocal A y))
  simp_rw [splitLocal_project]
  change (∑ x, ∑ y, term x y) = _
  rw [Fintype.sum_prod_type (fun x => ∑ y, term x y)]
  simp_rw [Fintype.sum_prod_type (fun y => term _ y)]
  unfold tensorForm
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  rfl

private def singleWordIndex (d : ℕ) : Index d 1 ≃ Fin d where
  toFun x := x 0
  invFun a := fun _ => a
  left_inv x := funext fun i => by have he : i = 0 := Subsingleton.elim _ _; subst i; rfl
  right_inv _ := rfl

def combinedKernel {d r : ℕ} (α : ℝ) (u v : Word d r) : ℂ :=
  (α : ℂ) * (∏ i, phi (u i) (v i)) + (∏ i, unitEntry (u i) (v i))

theorem combined_nonneg {d r : ℕ} {α : ℝ} (h : IsUndistillable (d ^ r) 1 α)
    (Y : Op d r) (hY : Y.rank ≤ 2) : 0 ≤ (form (vector Y) (combinedKernel α)).re := by
  let e := (singleWordIndex (d ^ r)).trans (wordIndex d r).symm
  let p : Word (d ^ r) 1 ≃ Word d r := unzip.trans ((e.prodCongr e).trans unzip.symm)
  have applyPair (w : Word (d ^ r) 1) (i : Fin r) :
      p w i = (e (fun j => (w j).1) i, e (fun j => (w j).2) i) := rfl
  have hsame (x y : Index (d ^ r) 1) : e x = e y ↔ x 0 = y 0 := by
    change e x = e y ↔ singleWordIndex (d ^ r) x = singleWordIndex (d ^ r) y
    simp
  have heq (w z : Word (d ^ r) 1) : p w = p z ↔ w 0 = z 0 := by
    constructor
    · intro hz
      rw [p.injective hz]
    · intro hz
      congr 1
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simpa [hi] using hz
  have hop (u v : Word (d ^ r) 1) :
      combinedKernel α (p u) (p v) = activeKernel α (u 0) (v 0) := by
    unfold combinedKernel activeKernel unitEntry phi
    simp only [Fintype.prod_boole, ← funext_iff, forall_and]
    simp only [heq, applyPair, hsame]
  have heqForm : form (vector Y) (combinedKernel α) = (qWord α (Y.submatrix e e) : ℂ) := by
    rw [← form_Q]
    unfold form
    rw [← p.sum_comp]
    simp_rw [← p.sum_comp, hop, Fin.prod_univ_one]
    rfl
  rw [heqForm, Complex.ofReal_re]
  exact undistillable_words.mp h (Y.submatrix e e) (by rwa [Matrix.rank_submatrix])

/-- Combine any active set into one local register and compress all auxiliary registers. -/
theorem combined_lift_nonneg {d m n k : ℕ} (hd : 0 < d) (A : (Fin m ⊕ Fin n) ≃ Fin k)
    (B : Fin n → Bool) {α : ℝ} (h : IsUndistillable (d ^ m) 1 α) (X : Op d k) (hX : X.rank ≤ 2) :
    0 ≤ (form (vector X) (fun u v =>
      let p := (splitWords A (Local d)).symm u
      let q := (splitWords A (Local d)).symm v
      combinedKernel α p.1 q.1 * ∏ i, tailKernel (B i) (p.2 i) (q.2 i))).re := by
  rw [tensorForm_split_pullback A X (combinedKernel α) (fun p q => ∏ i, tailKernel (B i) (p i) (q i))]
  have frame : (fun p q : Index d n × Index d n => ∏ i, tailKernel (B i) (wordPair p i) (wordPair q i)) =
      productFrame (fun l : Fin n → TailFrame d => ∏ i, tailWeight (B i) (l i))
        (fun l x => ∏ i, tailLeft (l i) (x i)) (fun l x => ∏ i, tailRight (l i) (x i)) := by
    funext p q
    exact tail_tensor_frame hd B p q
  rw [frame]
  apply tensorForm_frame_nonneg
  · exact fun l => Finset.prod_nonneg fun i _ => tailWeight_nonneg hd (B i) (l i)
  · intro Y hY
    rw [← form_pairVector Y (combinedKernel α)]
    exact combined_nonneg h Y hY
  · rwa [Matrix.rank_submatrix]

private theorem hit_miss_sum {d : ℕ} (p q : Local d) : hit p q + miss p q = unitEntry p q := by
  unfold miss
  ring

private theorem tail_kernel_sum {d : ℕ} (b : Bool) (p q : Local d) :
    ((if b then 0 else 1) : ℂ) * hit p q + miss p q = tailKernel b p q := by
  cases b <;> simp [tailKernel, hit_miss_sum]

private theorem form_add_kernel {ι : Type*} [Fintype ι] (x : ι → ℂ) (F G : ι → ι → ℂ) :
    form x (fun u v => F u v + G u v) = form x F + form x G := by
  simp [form, add_mul, mul_add, Finset.sum_add_distrib]

private theorem form_mul_kernel {ι : Type*} [Fintype ι] (x : ι → ℂ) (a : ℂ) (F : ι → ι → ℂ) :
    form x (fun u v => a * F u v) = a * form x F := by
  simp only [form, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem combined_spectral_lift {d m n k : ℕ} (hd : 0 < d) (E : (Fin m ⊕ Fin n) ≃ Fin k)
    (B : Fin n → Bool) {α : ℝ} (h : IsUndistillable (d ^ m) 1 α) (X : Op d k) (hX : X.rank ≤ 2) :
    0 ≤ ∑ s : Finset (Fin k),
      (tensorCoeff (fun i => Sum.elim (fun _ => 1) (fun j => if B j then 0 else 1) (E.symm i)) (fun _ => 1) s +
        α * d ^ m * tensorCoeff (fun i => Sum.elim (fun _ => 1) (fun j => if B j then 0 else 1) (E.symm i))
          (fun i => Sum.elim (fun _ => 0) (fun _ => 1) (E.symm i)) s) * weight X s := by
  let a : Fin k → ℝ := fun i => Sum.elim (fun _ => 1) (fun j => if B j then 0 else 1) (E.symm i)
  let b : Fin k → ℝ := fun i => Sum.elim (fun _ => 0) (fun _ => 1) (E.symm i)
  let choiceKernel := fun (c : Fin k → ℝ) (u v : Word d k) => Finset.univ.prod (fun i : Fin k =>
    (a i : ℂ) * @hit d (u i) (v i) + (c i : ℂ) * @miss d (u i) (v i))
  have hK (u v : Word d k) :
      (let p := (splitWords E (Local d)).symm u
       let q := (splitWords E (Local d)).symm v
       combinedKernel α p.1 q.1 * ∏ i, tailKernel (B i) (p.2 i) (q.2 i)) =
      choiceKernel (fun _ => 1) u v + (((α * d ^ m : ℝ)) : ℂ) * choiceKernel b u v := by
    have hU (w : Word d k) (i : Fin m) : ((splitWords E (Local d)).symm w).1 i = w (E (.inl i)) := by
      conv_rhs => rw [← (splitWords E (Local d)).apply_symm_apply w]; simp only [splitWords_left]
    have hV (w : Word d k) (i : Fin n) : ((splitWords E (Local d)).symm w).2 i = w (E (.inr i)) := by
      conv_rhs => rw [← (splitWords E (Local d)).apply_symm_apply w]; simp only [splitWords_right]
    have haux (i : Fin n) : ((a (E (.inr i)) : ℝ) : ℂ) = (if B i then 0 else 1) := by
      cases hi : B i <;> simp [a, hi]
    have hp (p q : Local d) : phi p q = (d : ℂ) * hit p q := by
      have hzero : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      unfold hit
      field_simp
    dsimp only [choiceKernel, combinedKernel]
    rw [← E.prod_comp, ← E.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [hU, hV, Complex.ofReal_one, one_mul, haux, tail_kernel_sum,
      show ∀ i : Fin m, a (E (.inl i)) = 1 by intro i; simp [a],
      show ∀ i : Fin m, b (E (.inl i)) = 0 by intro i; simp [b],
      show ∀ i : Fin n, b (E (.inr i)) = 1 by intro i; simp [b],
      hit_miss_sum, Complex.ofReal_zero, zero_mul, add_zero, hp,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  have hh := combined_lift_nonneg hd E B h X hX
  simp only [hK] at hh
  rw [form_add_kernel, form_mul_kernel, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hh
  change 0 ≤ _ + (α * d ^ m) * _ at hh
  have hform (c : Fin k → ℝ) : (form (vector X) (choiceKernel c)).re =
      ∑ s : Finset (Fin k), tensorCoeff a c s * weight X s := tensorCoeff_form X a c
  rw [hform, hform] at hh
  change 0 ≤ ∑ s : Finset (Fin k), (tensorCoeff a (fun _ => 1) s + _ * tensorCoeff a b s) * weight X s
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simpa only [mul_assoc] using hh

theorem combined_fixed_nonneg {d k r : ℕ} (hd : 0 < d) (A : Finset (Fin k)) (hA : A.card = r)
    {α : ℝ} (h : IsUndistillable (d ^ r) 1 α) (X : Op d k) (hX : X.rank ≤ 2) :
    0 ≤ ∑ s : Finset (Fin k), (fixedCoeff (1 : ℝ) A ∅ s + (if s = A then α * d ^ r else 0)) * weight X s := by
  classical
  let eA : Fin r ≃ A := (A.equivFinOfCardEq hA).symm
  let eC : Fin Aᶜ.card ≃ {i : Fin k // i ∉ A} := (Aᶜ.equivFin).symm.trans
    (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))
  let E := (Equiv.sumCongr eA eC).trans (Equiv.sumCompl (· ∈ A))
  have ha (i : Fin k) : Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) (E.symm i) = if i ∈ A then 1 else 0 := by
    by_cases hi : i ∈ A
    · simp [E, Equiv.sumCompl_symm_apply_of_pos hi, hi]
    · simp [E, Equiv.sumCompl_symm_apply_of_neg hi, hi]
  have hb (i : Fin k) : Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (E.symm i) = if i ∈ A then 0 else 1 := by
    by_cases hi : i ∈ A
    · simp [E, Equiv.sumCompl_symm_apply_of_pos hi, hi]
    · simp [E, Equiv.sumCompl_symm_apply_of_neg hi, hi]
  have hf₁ (s : Finset (Fin k)) :
      (∏ i ∈ s, if i ∈ A then (1 : ℝ) else 0) = fixedCoeff (1 : ℝ) A ∅ s := by
    simp [Finset.prod_boole, fixedCoeff, Finset.subset_iff]
  have hf₂ (s : Finset (Fin k)) :
      (∏ i ∈ sᶜ, if i ∈ A then (0 : ℝ) else 1) = if A ⊆ s then 1 else 0 := by
    have he : (∀ i ∈ sᶜ, i ∉ A) ↔ A ⊆ s := by
      simp only [Finset.mem_compl, Finset.subset_iff]
      exact ⟨fun hn i hi => by_contra (fun hh => hn i hh hi), fun hs i hi hn => hi (hs hn)⟩
    have hh (i : Fin k) : (if i ∈ A then (0 : ℝ) else 1) = if i ∉ A then 1 else 0 := by
      by_cases hi : i ∈ A <;> simp [hi]
    simp_rw [hh]
    simp only [Finset.prod_boole, he]
  have hv (s : Finset (Fin k)) :
      α * d ^ r * (fixedCoeff (1 : ℝ) A ∅ s * (if A ⊆ s then 1 else 0)) =
        if s = A then α * d ^ r else 0 := by
    by_cases hs : s ⊆ A <;> by_cases ht : A ⊆ s
    · have hsame : s = A := Finset.Subset.antisymm hs ht
      subst A
      simp [fixedCoeff]
    · have hn : s ≠ A := fun he => ht (by simp [he])
      simp [fixedCoeff, hs, ht, hn]
    · have hn : s ≠ A := fun he => hs (by simp [he])
      simp [fixedCoeff, hs, ht, hn]
    · have hn : s ≠ A := fun he => hs (by simp [he])
      simp [fixedCoeff, hs, ht, hn]
  have H := combined_spectral_lift hd E (fun _ => true) h X hX
  simp only [ite_true] at H
  simp_rw [tensorCoeff, ha, hb, Finset.prod_const_one, mul_one, hf₁, hf₂, hv] at H
  exact H

theorem combined_grouped_nonneg {d k r : ℕ} (hd : 0 < d) {α : ℝ}
    (h : IsUndistillable (d ^ r) 1 α) (X : Op d k) (hX : X.rank ≤ 2) :
    0 ≤ ∑ j : Fin (k + 1), (rowSumCoeff r 0 (1 : ℝ) (canonicalMask j) +
      (if j.val = r then α * d ^ r else 0)) * profile X j := by
  classical
  let active : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard r
  have lifted : 0 ≤ ∑ A ∈ active, ∑ s : Finset (Fin k),
      (fixedCoeff (1 : ℝ) A ∅ s + (if s = A then α * d ^ r else 0)) * weight X s :=
    Finset.sum_nonneg fun A hA => combined_fixed_nonneg hd A (Finset.mem_powersetCard.mp hA).2 h X hX
  rw [Finset.sum_comm] at lifted
  have aggregate (s : Finset (Fin k)) :
      (∑ A ∈ active, (fixedCoeff (1 : ℝ) A ∅ s + (if s = A then α * d ^ r else 0))) =
        rowSumCoeff r 0 (1 : ℝ) (canonicalMask ⟨s.card, numHits_lt s⟩) + (if s.card = r then α * d ^ r else 0) := by
    rw [← rowSumCoeff_by_card r 0 (1 : ℝ) s, rowSumCoeff_sparse, Finset.sum_add_distrib]
    simp [active, Finset.mem_powersetCard]
  simp_rw [← Finset.sum_mul, aggregate] at lifted
  unfold profile
  rw [← sum_by_hits (weight X) (fun j => rowSumCoeff r 0 (1 : ℝ) (canonicalMask j) +
    (if j.val = r then α * d ^ r else 0))]
  exact lifted

end WernerStage4





namespace WernerStage4

open scoped BigOperators ComplexConjugate

/-- The squared trace is bounded by rank times the squared Frobenius norm. -/
theorem trace_sq_le_rank_mul_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) : Complex.normSq X.trace ≤ (X.rank : ℝ) * frobeniusSq X := by
  let B := EuclideanSpace.basisFun ι ℂ
  let e := LinearMap.toMatrixOrthonormal B
  let f := e.symm X
  let U := LinearMap.range f
  let P := U.starProjection.toLinearMap
  let M := e P
  have hU : LinearMap.IsProj U P := ⟨U.starProjection_apply_mem,
    fun x hx => U.starProjection_eq_self_iff.mpr hx⟩
  have hRank : X.rank = Module.finrank ℂ U := X.rank_eq_finrank_range_toLin B.toBasis B.toBasis
  have hTrace : M.trace = (X.rank : ℂ) := by
    have eq : LinearMap.trace ℂ _ P = M.trace := LinearMap.trace_eq_matrix_trace ℂ B.toBasis P
    rw [← eq, hU.trace, ← hRank]
  have hStar : M.conjTranspose = M := by
    change star (e P) = e P
    rw [← map_star]
    exact congrArg e U.starProjection_isSymmetric.adjoint_eq
  have hSquare : M.conjTranspose * M = M := by
    rw [hStar, ← map_mul]
    apply congrArg e
    apply LinearMap.ext
    intro x
    exact hU.map_id _ (hU.map_mem x)
  have hX : M.conjTranspose * X = X := by
    rw [hStar, ← e.apply_symm_apply X]
    change e P * e f = e f
    rw [← map_mul]
    apply congrArg e
    apply LinearMap.ext
    intro x
    exact hU.map_id _ (LinearMap.mem_range_self f x)
  let v (A : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (pairVector A)
  have tr (A C : Matrix ι ι ℂ) : inner ℂ (v A) (v C) = (A.conjTranspose * C).trace := by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, pairVector,
      Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have nv (A : Matrix ι ι ℂ) : ‖v A‖ ^ 2 = frobeniusSq A := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, pairVector, frobeniusSq, Fintype.sum_prod_type, Complex.normSq_eq_norm_sq]
  have hM : frobeniusSq M = (X.rank : ℝ) := by
    have hm := congrArg Complex.re ((tr M M).trans (congrArg Matrix.trace hSquare))
    have hn : (inner ℂ (v M) (v M)).re = ‖v M‖ ^ 2 := by
      have eq : inner ℂ (v M) (v M) = (‖v M‖ : ℂ) ^ 2 :=
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v M)
      rw [eq, ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa only [hn, nv, hTrace, Complex.natCast_re] using hm
  have h := (sq_le_sq₀ (norm_nonneg (inner ℂ (v M) (v X)))
    (mul_nonneg (norm_nonneg (v M)) (norm_nonneg (v X)))).mpr (norm_inner_le_norm (v M) (v X))
  simpa only [tr M X, hX, ← Complex.normSq_eq_norm_sq X.trace, mul_pow, nv, hM] using h

private theorem form_single_copy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (α : ℝ) :
    (form (pairVector X) (fun p q => (if p = q then 1 else 0) +
      (α : ℂ) * (if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0))).re =
      frobeniusSq X + α * Complex.normSq X.trace := by
  have idForm : form (pairVector X) (fun p q => if p = q then 1 else 0) = (frobeniusSq X : ℂ) := by
    unfold form
    trans ∑ p : ι × ι, (Complex.normSq (pairVector X p) : ℂ)
    · apply Finset.sum_congr rfl
      intro p _
      rw [Fintype.sum_eq_single p]
      · simp [Complex.normSq_eq_conj_mul_self]
      · intro q hq
        simp [Ne.symm hq]
    · simp [Fintype.sum_prod_type, pairVector, frobeniusSq, Complex.ofReal_sum]
  let diag (p : ι × ι) := if p.1 = p.2 then pairVector X p else 0
  have sumDiag : ∑ p, diag p = X.trace := by
    rw [Fintype.sum_prod_type]
    simp [diag, Matrix.trace, Matrix.diag, pairVector]
  have phiForm : form (pairVector X) (fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0) =
      (Complex.normSq X.trace : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, ← sumDiag]
    unfold form
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [diag, hp, hq]
  rw [form_add_kernel, form_mul_kernel, idForm, phiForm, Complex.add_re, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_re]

theorem all_dimensions_one_copy (d : ℕ) : IsUndistillable d 1 (-1 / 2) := by
  apply undistillable_words.mpr
  intro X hX
  have formula := congrArg Complex.re (form_Q (-1 / 2) X)
  rw [Complex.ofReal_re] at formula
  simp only [Fin.prod_univ_one] at formula
  rw [form_pairVector] at formula
  have eq1 (x y : Index d 1) : x 0 = y 0 ↔ x = y := by
    constructor
    · intro h
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simpa [hi] using h
    · intro h
      rw [h]
  have eq2 (p q : Index d 1 × Index d 1) :
      ((p.1 0, p.2 0) = (q.1 0, q.2 0)) ↔ p = q := by
    simp [Prod.ext_iff, eq1]
  simp only [unitEntry, phi, wordPair, eq2, eq1, add_comm] at formula
  rw [form_single_copy] at formula
  rw [← formula]
  have trace := trace_sq_le_rank_mul_frobenius X
  have hR : (X.rank : ℝ) ≤ 2 := by exact_mod_cast hX
  have nonneg : 0 ≤ frobeniusSq X := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have rbound := mul_le_mul_of_nonneg_right hR nonneg
  linarith

end WernerStage4



namespace WernerStage4

/-- Appending a traceless matrix unit gives a rank-preserving test in the larger system. -/
theorem undistillable_predecessor {d m : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (h : IsUndistillable d (m+1) α) : IsUndistillable d m α := by
  classical
  apply undistillable_words.mpr
  intro X hX
  let a : Index d 1 := fun _ => ⟨0, by omega⟩
  let b : Index d 1 := fun _ => ⟨1, by omega⟩
  let L : Matrix (Index d m × Index d 1) (Index d m) ℂ :=
    fun p i => if p.1 = i ∧ p.2 = a then 1 else 0
  let R : Matrix (Index d m) (Index d m × Index d 1) ℂ :=
    fun j q => if q.1 = j ∧ q.2 = b then 1 else 0
  let P := L * X * R
  have hp (i j : Index d m) (p q : Index d 1) :
      P (i, p) (j, q) = if (p,q) = (a,b) then X i j else 0 := by
    change ((L * X) * R) (i,p) (j,q) = _
    simp only [Matrix.mul_apply]
    by_cases ha : p = a <;> by_cases hb : q = b <;>
      simp [L, R, ha, hb, ite_mul, mul_ite, eq_comm]
  have hrank : P.rank ≤ 2 :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hX)
  let E : (Fin m ⊕ Fin 1) ≃ Fin (m+1) := finSumFinEquiv
  let e := splitWords E (Fin d)
  let Y : Op d (m+1) := P.submatrix e.symm e.symm
  have hY : Y.rank ≤ 2 := by rw [show Y = P.submatrix e.symm e.symm from rfl, Matrix.rank_submatrix]; exact hrank
  have hform : form (vector Y) (fun u v => ∏ i, activeKernel α (u i) (v i)) =
      tensorForm P (fun p q => ∏ i : Fin m, activeKernel α (wordPair p i) (wordPair q i))
        (fun p q => activeKernel α (wordPair p 0) (wordPair q 0)) := by
    have hfun : ∀ i : Fin (m+1),
        Sum.elim (fun _ : Fin m => @activeKernel d α) (fun _ : Fin 1 => activeKernel α) (E.symm i) =
          activeKernel α := fun i => by cases E.symm i <;> rfl
    have hsplit := tensorForm_split E Y
      (fun _ => @activeKernel d α) (fun _ => @activeKernel d α)
    simp_rw [hfun, Fin.prod_univ_one] at hsplit
    have he : Y.submatrix e e = P := by ext i j; simp [Y, Matrix.submatrix_apply]
    simpa only [e, ← he] using hsplit
  have hab : a 0 ≠ b 0 := by
    intro hab
    have hv := congrArg Fin.val hab
    change 0 = 1 at hv
    omega
  have hunit : activeKernel α (wordPair (a,b) 0) (wordPair (a,b) 0) = 1 := by
    simp [activeKernel, wordPair, phi, unitEntry, hab]
  have hval : tensorForm P (fun p q => ∏ i : Fin m, activeKernel α (wordPair p i) (wordPair q i))
        (fun p q => activeKernel α (wordPair p 0) (wordPair q 0)) =
        form (vector X) (fun u v => ∏ i, activeKernel α (u i) (v i)) := by
    rw [form_pairVector]
    unfold tensorForm form pairVector
    simp_rw [hp]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_eq_single (a,b)]
    · rw [Fintype.sum_eq_single (a,b)]
      · simp [hunit]
      · intro q hq
        simp [hq]
    · intro p hp
      simp [hp]
  have hcopy := undistillable_words.mp h Y hY
  have key : qWord α Y = qWord α X := by
    have fY := congrArg Complex.re (form_Q α Y)
    have fX := congrArg Complex.re (form_Q α X)
    change (form (vector Y) (fun u v => ∏ i, activeKernel α (u i) (v i))).re = qWord α Y at fY
    change (form (vector X) (fun u v => ∏ i, activeKernel α (u i) (v i))).re = qWord α X at fX
    rw [hform, hval] at fY
    exact fY.symm.trans fX
  simpa only [key] using hcopy

end WernerStage4

namespace WernerStage4

/-- A simultaneous change of row and column basis indices preserves rank and the form. -/
theorem relabel_invariants {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (X : Matrix κ κ ℂ) (T : κ × κ → κ × κ → ℂ) :
    (X.submatrix e e).rank = X.rank ∧
      form (pairVector (X.submatrix e e)) (fun p q => T (e.prodCongr e p) (e.prodCongr e q)) =
        form (pairVector X) T := by
  refine ⟨Matrix.rank_submatrix X e e, ?_⟩
  unfold form
  rw [← (e.prodCongr e).sum_comp]
  simp_rw [← (e.prodCongr e).sum_comp]
  rfl

def permuteWordIndex {d k : ℕ} (p : Equiv.Perm (Fin k)) : Index d k ≃ Index d k :=
  Equiv.arrowCongr p (Equiv.refl (Fin d))

/-- Arbitrary subsystem permutations act simultaneously on the two local tensor indices. -/
theorem subsystem_permutation_invariants {d k : ℕ} (p : Equiv.Perm (Fin k))
    (X : Op d k) (T : Index d k × Index d k → Index d k × Index d k → ℂ) :
    let e := permuteWordIndex (d := d) p
    (X.submatrix e e).rank = X.rank ∧
      form (pairVector (X.submatrix e e)) (fun u v => T (e.prodCongr e u) (e.prodCongr e v)) =
        form (pairVector X) T :=
  relabel_invariants (permuteWordIndex p) X T

/-- Order the sites of every block and encode block i in its own dimension d ^ r i. -/
def regroupWordIndex {d k m : ℕ} (r : Fin m → ℕ) (E : (Σ i, Fin (r i)) ≃ Fin k) :
    ((i : Fin m) → Fin (d ^ r i)) ≃ Index d k :=
  (Equiv.piCongrRight (fun i => (wordIndex d (r i)).symm)).trans
    ((Equiv.piCurry (fun _ _ => Fin d)).symm.trans (Equiv.piCongrLeft' (fun _ => Fin d) E))

@[simp] theorem regroupWordIndex_apply {d k m : ℕ} {r : Fin m → ℕ}
    (E : (Σ i, Fin (r i)) ≃ Fin k) (x : (i : Fin m) → Fin (d ^ r i)) (i : Fin m) (j : Fin (r i)) :
    regroupWordIndex r E x (E ⟨i,j⟩) = (wordIndex d (r i)).symm (x i) j := by
  change (fun s : Σ i, Fin (r i) =>
    (wordIndex d (r s.1)).symm (x s.1) s.2) (E.symm (E ⟨i,j⟩)) = _
  rw [E.symm_apply_apply]

/-- Grouping any finite partition preserves rank and the sitewise tensor-product form. -/
theorem subsystem_blocks_invariants {d k m : ℕ} (r : Fin m → ℕ)
    (E : (Σ i, Fin (r i)) ≃ Fin k) (X : Op d k) (F : Fin k → Local d → Local d → ℂ) :
    let e := regroupWordIndex r E
    (X.submatrix e e).rank = X.rank ∧
      form (pairVector (X.submatrix e e)) (fun u v =>
        ∏ i : Fin m, ∏ j : Fin (r i), F (E ⟨i,j⟩)
          ((wordIndex d (r i)).symm (u.1 i) j, (wordIndex d (r i)).symm (u.2 i) j)
          ((wordIndex d (r i)).symm (v.1 i) j, (wordIndex d (r i)).symm (v.2 i) j)) =
      form (vector X) (fun u v => ∏ j, F j (u j) (v j)) := by
  rw [form_pairVector]
  let T := fun (u v : Index d k × Index d k) => ∏ j, F j (wordPair u j) (wordPair v j)
  have h := relabel_invariants (regroupWordIndex r E) X T
  refine ⟨h.1, h.2 ▸ ?_⟩
  congr 1
  funext u v
  unfold T
  rw [← E.prod_comp, Fintype.prod_sigma]
  simp only [wordPair, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, regroupWordIndex_apply]

end WernerStage4

namespace WernerStage4

private theorem phase_moment {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) :
    (∑ l : Fin 4, phase l ^ a * conj (phase l) ^ b) = if a = b then 4 else 0 := by
  interval_cases a <;> interval_cases b <;>
    simp [Fin.sum_univ_succ, phase, pow_two] <;> ring

private theorem all_phase_sum {d : ℕ} (p q : Local d) :
    (∑ f : Fin d → Fin 4, rankOne (productVector (phase ∘ f) (phase ∘ f)) p q) =
      if p = q ∨ (p.1 = p.2 ∧ q.1 = q.2) then (4 : ℂ)^d else 0 := by
  classical
  let a : Fin d → ℕ := fun i => (if i = p.1 then 1 else 0) + (if i = q.2 then 1 else 0)
  let b : Fin d → ℕ := fun i => (if i = p.2 then 1 else 0) + (if i = q.1 then 1 else 0)
  have ha (i : Fin d) : a i ≤ 2 := by unfold a; split_ifs <;> omega
  have hb (i : Fin d) : b i ≤ 2 := by unfold b; split_ifs <;> omega
  have hpair : (∀ i, a i = b i) ↔ p = q ∨ (p.1 = p.2 ∧ q.1 = q.2) := by
    rcases p with ⟨p₁,p₂⟩
    rcases q with ⟨q₁,q₂⟩
    constructor
    · intro h
      have hm : p₁ = p₂ ∨ p₁ = q₁ := by
        by_contra! hn
        have H := h p₁
        simp [a, b, hn.1, hn.2] at H
      rcases hm with he | he
      · right
        refine ⟨he, ?_⟩
        subst p₂
        by_contra hn
        have H := h q₂
        simp [a, b, Ne.symm hn] at H
      · left
        subst q₁
        have he : p₂ = q₂ := by
          by_contra hn
          have H := h q₂
          simp [a, b, Ne.symm hn] at H
        exact Prod.ext rfl he
    · rintro (e | ⟨hp,hq⟩) i
      · cases e
        simp [a, b, add_comm]
      · change p₁ = p₂ at hp
        change q₁ = q₂ at hq
        subst p₂
        subst q₂
        simp [a, b]
  have hcalc (f : Fin d → Fin 4) :
      rankOne (productVector (phase ∘ f) (phase ∘ f)) p q =
        ∏ i : Fin d, phase (f i) ^ a i * conj (phase (f i)) ^ b i := by
    have hpow (v : ℂ) (P : Prop) [Decidable P] :
        v ^ (if P then 1 else (0 : ℕ)) = if P then v else 1 := by
      split <;> simp
    simp only [rankOne, productVector, a, b, Function.comp_apply, map_mul, starRingEnd_self_apply,
      pow_add, hpow, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp only [hcalc]
  rw [← Fintype.prod_sum (fun i l => phase l ^ a i * conj (phase l) ^ b i)]
  simp_rw [fun i => phase_moment (ha i) (hb i)]
  simp_rw [show ∀ i, (if a i = b i then (4 : ℂ) else 0) = 4 *
    (if a i = b i then 1 else 0) by intro i; split <;> simp]
  rw [Finset.prod_mul_distrib, Fintype.prod_boole]
  simp [hpair, mul_ite]

abbrev SameFrame (d : ℕ) := (Fin d → Fin 4) ⊕ Fin d

noncomputable def sameWeight (d : ℕ) : SameFrame d → ℝ
  | .inl _ => 1 / 4^d
  | .inr _ => 1

def sameVector {d : ℕ} : SameFrame d → Fin d → ℂ
  | .inl f => phase ∘ f
  | .inr i => unitVector i

theorem sameWeight_nonneg (d : ℕ) (f : SameFrame d) : 0 ≤ sameWeight d f := by
  cases f <;> simp [sameWeight]

/-- Exact product-frame identity for the grouped auxiliary effect I + Φ. -/
theorem same_frame {d : ℕ} (p q : Local d) :
    productFrame (sameWeight d) sameVector sameVector p q = unitEntry p q + phi p q := by
  unfold productFrame
  rw [Fintype.sum_sum_type]
  simp only [sameWeight, sameVector, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_ofNat, one_mul, ← Finset.mul_sum, all_phase_sum]
  have hdiag :
      (∑ i : Fin d, rankOne (productVector (unitVector i) (unitVector i)) p q) =
        diagonal p * unitEntry p q := by
    simp only [rankOne, productVector, conj_unitVector, pairUnit_mul]
    have hconj (i : Fin d) : conj (pairUnit i i q) = pairUnit i i q := by
      unfold pairUnit
      split <;> simp
    simp_rw [hconj]
    exact sum_twoDiag p q
  rw [hdiag]
  by_cases he : p = q <;> by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
  all_goals
    try subst q
    simp_all [unitEntry, phi, diagonal, pow_ne_zero d (show (4:ℂ) ≠ 0 by norm_num)]

end WernerStage4
