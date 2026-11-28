import AppendixKernel
import AppendixPhase
import Stage7AppendixBlocks

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

private lemma diagonal4 (a b c d e f g h : Fin 8) (q : ℚ) :
    q * delta a b * delta c d * delta e f * delta g h =
      if a == b && c == d && e == f && g == h then q else 0 := by
  by_cases h₁ : a = b <;> by_cases h₂ : c = d <;>
    by_cases h₃ : e = f <;> by_cases h₄ : g = h <;> simp [delta, *]

private lemma permutation_sum (a b c d : Fin 8) (u : Fin 4 → Fin 8) :
    (WernerStage7Blocks.permutationSum a b c d (u 0) (u 1) (u 2) (u 3) : ℚ) =
      (permutationsWithCoefficients.map fun (π,q) =>
        q * delta a (u (π 0)) * delta b (u (π 1)) *
          delta c (u (π 2)) * delta d (u (π 3))).sum := by
  simp only [WernerStage7Blocks.permutationSum, permutationsWithCoefficients, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  push_cast
  simp only [diagonal4]
  ring

private lemma q40_cast (p q : Four 8) :
    (WernerStage7Blocks.q40 p q : ℚ) = appendixQ40At 1 p q := by
  rw [show WernerStage7Blocks.q40 p q = WernerStage7Blocks.permutationSum
    p.1.1 q.1.2 p.2.1 p.2.2
    (![q.1.1,p.1.2,q.2.1,q.2.2] (0 : Fin 4)) (![q.1.1,p.1.2,q.2.1,q.2.2] (1 : Fin 4))
    (![q.1.1,p.1.2,q.2.1,q.2.2] (2 : Fin 4)) (![q.1.1,p.1.2,q.2.1,q.2.2] (3 : Fin 4)) from rfl,
    permutation_sum]
  rfl

private lemma qt40_cast (p q : Four 8) :
    (WernerStage7Blocks.qt40 p q : ℚ) = appendixQ40At 0 p q := by
  rw [show WernerStage7Blocks.qt40 p q = WernerStage7Blocks.permutationSum
    q.1.1 p.1.2 p.2.1 p.2.2
    (![p.1.1,q.1.2,q.2.1,q.2.2] (0 : Fin 4)) (![p.1.1,q.1.2,q.2.1,q.2.2] (1 : Fin 4))
    (![p.1.1,q.1.2,q.2.1,q.2.2] (2 : Fin 4)) (![p.1.1,q.1.2,q.2.1,q.2.2] (3 : Fin 4)) from rfl,
    permutation_sum]
  rfl

private lemma j40_cast (p q : Four 8) :
    (WernerStage7Blocks.j40 p q : ℚ) = 40 * appendixJ p q := by
  have ic (b : Prop) [Decidable b] (z : ℤ) : ((if b then z else 0 : ℤ) : ℚ) =
      if b then (z : ℚ) else 0 := by split <;> simp
  have dc (a b c d : Fin 8) (r : ℚ) : r * delta a b * delta c d =
      if a = b ∧ c = d then r else 0 := by
    by_cases h₁ : a = b <;> by_cases h₂ : c = d <;> simp [delta, *]
  have dp (a b c d : Fin 8) (r : ℚ) : r * delta (a,c) (b,d) =
      if a = b ∧ c = d then r else 0 := by
    by_cases h₁ : a = b <;> by_cases h₂ : c = d <;> simp [delta, Prod.mk.injEq, *]
  simp only [WernerStage7Blocks.j40, appendixJ, familyChoi, choiL, choiM,
    Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, ic, dc, dp]
  ring

private lemma gram_cast (kind : Fin 3) (p q : Four 8) :
    (WernerStage7Blocks.intGram kind p q : ℚ) = appendixGram kind p q := by
  fin_cases kind
  · change ((WernerStage7Blocks.j40 p q + WernerStage7Blocks.q40 p q : ℤ) : ℚ) =
      40 * appendixJ p q + appendixQ40At 1 p q
    simp only [Int.cast_add, j40_cast, q40_cast]
  · change ((WernerStage7Blocks.j40 p q - WernerStage7Blocks.q40 p q : ℤ) : ℚ) =
      40 * appendixJ p q - appendixQ40At 1 p q
    simp only [Int.cast_sub, j40_cast, q40_cast]
  · exact qt40_cast p q

private lemma gram_complex_cast (kind : Fin 3) (p q : Four 8) :
    (WernerStage7Blocks.intGram kind p q : ℂ) = (appendixGram kind p q : ℂ) := by
  exact_mod_cast gram_cast kind p q

def AppendixOrbits : Prop :=
  ∀ (kind : Fin 3) (p : Four 8), ∃ b : Fin 5, ∃ e : Equiv.Perm (Fin 8),
    phase (appendixSite kind) (relabel e p) =
      phase (appendixSite kind) (appendixRepresentative kind b)

def AppendixRepCoverage : Prop :=
  ∀ (kind : Fin 3) (b : Fin 5) (p : Four 8),
    phase (appendixSite kind) p = phase (appendixSite kind) (appendixRepresentative kind b) →
    ∃ i : Fin (WernerStage7Blocks.blockSize b), WernerStage7Blocks.repWord kind b i = p

theorem appendix_gram_psd (horbit : AppendixOrbits) (hcover : AppendixRepCoverage) (kind : Fin 3) :
    ((appendixGram kind).map (Rat.cast : ℚ → ℂ)).PosSemidef := by
  apply appendix_pos_of_representatives _ _ kind
  · intro k p
    exact horbit k p
  · intro k b
    classical
    let f := phase (appendixSite k)
    let r := appendixRepresentative k b
    let g (p : {p // f p = f r}) : Fin (WernerStage7Blocks.blockSize b) :=
      Classical.choose (hcover k b p.val p.property)
    have hg (p : {p // f p = f r}) : WernerStage7Blocks.repWord k b (g p) = p.val :=
      Classical.choose_spec (hcover k b p.val p.property)
    have H := (WernerStage7Blocks.block_pos k b).submatrix g
    convert H using 1
    apply Matrix.ext
    intro i j
    change (appendixGram k i.val j.val : ℂ) = (WernerStage7Blocks.intGram k
      (WernerStage7Blocks.repWord k b (g i)) (WernerStage7Blocks.repWord k b (g j)) : ℂ)
    rw [hg, hg, gram_complex_cast]

private lemma q_transpose (p q : Four 8) :
    transposeInput (appendixQ.map (Rat.cast : ℚ → ℂ)) p q =
      ((1 / 40 : ℚ) * appendixQ40At 0 p q : ℚ) := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases q with ⟨⟨e,f⟩,⟨g,h⟩⟩
  rfl

private lemma undo_scale {ι : Type*} (M : Square ι) (h : ((40 : ℝ) • M).PosSemidef) :
    M.PosSemidef := by
  have h' := h.smul (show (0 : ℝ) ≤ 1 / 40 by norm_num)
  rw [smul_smul] at h'
  norm_num at h'
  exact h'

theorem appendix_all_conditions (horbit : AppendixOrbits) (hcover : AppendixRepCoverage) :
    AppendixA := by
  change (((appendixJ.map Rat.cast + appendixQ.map Rat.cast) : Square (Four 8))).PosSemidef ∧
    (((appendixJ.map Rat.cast - appendixQ.map Rat.cast) : Square (Four 8))).PosSemidef ∧
    (transposeInput (appendixQ.map (Rat.cast : ℚ → ℂ))).PosSemidef ∧ _
  have h0 : (appendixGram 0).map (Rat.cast : ℚ → ℂ) =
      (40 : ℝ) • (appendixJ.map Rat.cast + appendixQ.map Rat.cast) := by
    apply Matrix.ext
    intro p q
    change (((40 : ℚ) * appendixJ p q + appendixQ40At 1 p q : ℚ) : ℂ) =
      ((40 : ℝ) : ℂ) * ((appendixJ p q : ℂ) + ((1 / 40 : ℚ) * appendixQ40At 1 p q : ℚ))
    push_cast
    ring
  have h1 : (appendixGram 1).map (Rat.cast : ℚ → ℂ) =
      (40 : ℝ) • (appendixJ.map Rat.cast - appendixQ.map Rat.cast) := by
    apply Matrix.ext
    intro p q
    change (((40 : ℚ) * appendixJ p q - appendixQ40At 1 p q : ℚ) : ℂ) =
      ((40 : ℝ) : ℂ) * ((appendixJ p q : ℂ) - ((1 / 40 : ℚ) * appendixQ40At 1 p q : ℚ))
    push_cast
    ring
  have h2 : (appendixGram 2).map (Rat.cast : ℚ → ℂ) =
      (40 : ℝ) • transposeInput (appendixQ.map (Rat.cast : ℚ → ℂ)) := by
    apply Matrix.ext
    intro p q
    change (appendixQ40At 0 p q : ℂ) =
      ((40 : ℝ) : ℂ) * transposeInput (appendixQ.map (Rat.cast : ℚ → ℂ)) p q
    rw [q_transpose]
    push_cast
    ring
  exact ⟨undo_scale _ (h0 ▸ appendix_gram_psd horbit hcover 0),
    undo_scale _ (h1 ▸ appendix_gram_psd horbit hcover 1),
    undo_scale _ (h2 ▸ appendix_gram_psd horbit hcover 2), appendix_complex_kernel⟩

end WernerStage7
