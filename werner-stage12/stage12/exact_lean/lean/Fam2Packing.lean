import Fam2Representative
import Stage11Fam2Phase

open Matrix WernerPeak
open scoped BigOperators ComplexOrder

namespace WernerStage12

open WernerStage7 (Four coord delta)
open WernerStage8 (Square)
open WernerPeak11 (realAtSite)
open WernerStage11 (fam2Forms)

private theorem realAtSite_relabel {d : ℕ} (terms : List (Equiv.Perm (Fin 4) × ℂ))
    (s : Fin 4) (e : Equiv.Perm (Fin d)) (p q : Four d) :
    realAtSite terms s (orbitRelabel e p) (orbitRelabel e q) = realAtSite terms s p q := by
  have h (x y : Four d) (i : Fin 4) :
      switched s (orbitRelabel e x) (orbitRelabel e y) i = e (switched s x y i) := by
    have hcoord (v : Four d) : coord (orbitRelabel e v) i = e (coord v i) := by fin_cases i <;> rfl
    simp only [switched, hcoord, apply_ite e]
  have hδ (a b : Fin d) : (delta (e a) (e b) : ℂ) = delta a b := by simp [delta, e.injective.eq_iff]
  simp only [realAtSite, h, hδ]

theorem fam2Forms_relabel {d : ℕ} (k : Fin 3) (e : Equiv.Perm (Fin d)) (p q : Four d) :
    fam2Forms d k (orbitRelabel e p) (orbitRelabel e q) = fam2Forms d k p q := by
  simp only [fam2Forms, realAtSite_relabel]

private def orient (k : Fin 3) {d : ℕ} (p : Four d) : Four d :=
  if k = 2 then flipRep p else p

private theorem orient_relabel (k : Fin 3) {d : ℕ} (e : Equiv.Perm (Fin d)) (p : Four d) :
    orbitRelabel e (orient k p) = orient k (orbitRelabel e p) := by
  by_cases hk : k = 2 <;> simp [orient, flipRep, orbitRelabel, hk]

private theorem representativeWord_inl {d : ℕ} (h : repLabels b ≤ d) (k : Fin 3) (i : Fin (repCoreSize b)) :
    representativeWord h k (.inl i) = orient k (mapWord (fixedLabel h) (repCore b i)) := rfl

private theorem representativeWord_inr {d : ℕ} (h : repLabels b ≤ d) (k : Fin 3)
    (a : Fin (d-repLabels b)) (i : Fin (repTailSize b)) :
    representativeWord h k (.inr (a,i)) = orient k (mapWord (oneLabel h a) (repTail b i)) := rfl

private theorem pattern_eq {d l : ℕ} (k : Fin 3) (f g : Fin l → Fin d)
    (hf : Function.Injective f) (hg : Function.Injective g) (p q : Four l) :
    fam2Forms d k (orient k (mapWord f p)) (orient k (mapWord f q)) =
      fam2Forms d k (orient k (mapWord g p)) (orient k (mapWord g q)) := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have h (w : Four l) : orbitRelabel e (mapWord f w) = mapWord g w := by
    simp only [mapWord, orbitRelabel, he]
  rw [← h p, ← h q, ← orient_relabel, ← orient_relabel, fam2Forms_relabel]

abbrev BlockCoreTail (b : Fin 5) := Fin (repCoreSize b) ⊕ Fin (repTailSize b)

def sampleLabel₀ {d : ℕ} {b : Fin 5} (hd : 6 ≤ d) : Fin (d-repLabels b) :=
  ⟨0, by have := repLabels_le_four b; omega⟩

def sampleLabel₁ {d : ℕ} {b : Fin 5} (hd : 6 ≤ d) : Fin (d-repLabels b) :=
  ⟨1, by have := repLabels_le_four b; omega⟩

def representativeBase {d : ℕ} {b : Fin 5} : RepresentativeIndex d b → BlockCoreTail b
  | .inl i => .inl i
  | .inr (_,i) => .inr i

def representativeSample {d : ℕ} {b : Fin 5} (a : Fin (d-repLabels b)) :
    BlockCoreTail b → RepresentativeIndex d b
  | .inl i => .inl i
  | .inr i => .inr (a,i)

noncomputable def representativeForm {d : ℕ} (hd : 6 ≤ d) (k : Fin 3) (b : Fin 5) :
    Square (RepresentativeIndex d b) :=
  (fam2Forms d k).submatrix
    (representativeWord ((repLabels_le_four b).trans (by omega)) k)
    (representativeWord ((repLabels_le_four b).trans (by omega)) k)

noncomputable def sameTailForm {d : ℕ} (hd : 6 ≤ d) (k : Fin 3) (b : Fin 5) :
    Square (Fin (repTailSize b)) :=
  (representativeForm hd k b).submatrix
    (fun i => .inr (sampleLabel₀ hd,i)) (fun j => .inr (sampleLabel₀ hd,j))

noncomputable def distinctTailForm {d : ℕ} (hd : 6 ≤ d) (k : Fin 3) (b : Fin 5) :
    Square (Fin (repTailSize b)) :=
  (representativeForm hd k b).submatrix
    (fun i => .inr (sampleLabel₀ hd,i)) (fun j => .inr (sampleLabel₁ hd,j))

noncomputable def zeroSumForm {d : ℕ} (hd : 6 ≤ d) (k : Fin 3) (b : Fin 5) :
    Square (Fin (repTailSize b)) :=
  fun i j => sameTailForm hd k b i j - distinctTailForm hd k b i j

noncomputable def constantForm {d : ℕ} (hd : 6 ≤ d) (k : Fin 3) (b : Fin 5) :
    Square (BlockCoreTail b) :=
  fun i j =>
    let A := representativeForm hd k b
    let m : ℂ := (d-repLabels b : ℕ)
    match i, j with
    | .inr v, .inr w => m * distinctTailForm hd k b v w + zeroSumForm hd k b v w
    | _, _ => m * A (representativeSample (sampleLabel₀ hd) i) (representativeSample (sampleLabel₀ hd) j)

private theorem representative_same_right {d : ℕ} (hd : 6 ≤ d) (k : Fin 3) (b : Fin 5)
    (a a' : Fin (d-repLabels b)) (i : BlockCoreTail b) (j : Fin (repTailSize b)) :
    representativeForm hd k b (representativeSample a i) (.inr (a,j)) =
      representativeForm hd k b (representativeSample a' i) (.inr (a',j)) := by
  let h : repLabels b ≤ d := (repLabels_le_four b).trans (by omega)
  cases i with
  | inl i =>
    simp only [representativeForm, representativeSample, submatrix_apply, representativeWord_inl, representativeWord_inr]
    have he := pattern_eq k (oneLabel h a) (oneLabel h a') (oneLabel_injective h a)
      (oneLabel_injective h a') (mapWord (fixedLabel (Nat.le_succ _)) (repCore b i)) (repTail b j)
    simpa only [mapWord_comp, oneLabel_fixed] using he
  | inr i =>
    simp only [representativeForm, representativeSample, submatrix_apply, representativeWord_inr]
    exact pattern_eq k _ _ (oneLabel_injective h a) (oneLabel_injective h a') _ _

private theorem representative_same_left {d : ℕ} (hd : 6 ≤ d) (k : Fin 3) (b : Fin 5)
    (a a' : Fin (d-repLabels b)) (i : Fin (repTailSize b)) (j : Fin (repCoreSize b)) :
    representativeForm hd k b (.inr (a,i)) (.inl j) =
      representativeForm hd k b (.inr (a',i)) (.inl j) := by
  let h : repLabels b ≤ d := (repLabels_le_four b).trans (by omega)
  simp only [representativeForm, submatrix_apply, representativeWord_inl, representativeWord_inr]
  have he := pattern_eq k (oneLabel h a) (oneLabel h a') (oneLabel_injective h a)
    (oneLabel_injective h a') (repTail b i) (mapWord (fixedLabel (Nat.le_succ _)) (repCore b j))
  simpa only [mapWord_comp, oneLabel_fixed] using he

private theorem representative_distinct {d : ℕ} (hd : 6 ≤ d) (k : Fin 3) (b : Fin 5)
    {a a' : Fin (d-repLabels b)} (ha : a ≠ a') (i j : Fin (repTailSize b)) :
    representativeForm hd k b (.inr (a,i)) (.inr (a',j)) = distinctTailForm hd k b i j := by
  let h : repLabels b ≤ d := (repLabels_le_four b).trans (by omega)
  let c : Fin (d-repLabels b) := sampleLabel₀ hd
  let c' : Fin (d-repLabels b) := sampleLabel₁ hd
  have hne : c ≠ c' := by intro he; exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
  simp only [distinctTailForm, representativeForm, submatrix_apply, representativeWord_inr]
  rw [← twoLabels_first h a a', ← twoLabels_last h a a', ← mapWord_comp, ← mapWord_comp]
  have he := pattern_eq k (twoLabels h a a') (twoLabels h c c')
    (twoLabels_injective h ha) (twoLabels_injective h hne)
    (mapWord (fixedLabel (Nat.le_succ _)) (repTail b i)) (mapWord lastLabel (repTail b j))
  rw [he, mapWord_comp, mapWord_comp, twoLabels_first, twoLabels_last]

/-- Concrete orbit-block identity, using two labels outside the representative support. -/
theorem representative_block_entries {d : ℕ} (hd : 6 ≤ d) (k : Fin 3) (b : Fin 5)
    (i j : RepresentativeIndex d b) :
    ((d-repLabels b : ℕ) : ℂ) * representativeForm hd k b i j =
      constantForm hd k b (representativeBase i) (representativeBase j) +
        match i, j with
        | .inr (a,u), .inr (a',v) => (((d-repLabels b : ℕ) : ℂ) * (if a = a' then 1 else 0) - 1) *
            zeroSumForm hd k b u v
        | _, _ => 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [constantForm, representativeBase, representativeSample]
    | inr j =>
      obtain ⟨a,j⟩ := j
      simp only [constantForm, representativeBase, representativeSample, add_zero]
      exact congrArg _ (representative_same_right hd k b a (sampleLabel₀ hd) (.inl i) j)
  | inr i =>
    obtain ⟨a,i⟩ := i
    cases j with
    | inl j =>
      simp only [constantForm, representativeBase, representativeSample, add_zero]
      exact congrArg _ (representative_same_left hd k b a (sampleLabel₀ hd) i j)
    | inr j =>
      obtain ⟨a',j⟩ := j
      by_cases he : a = a'
      · subst a'
        have h := representative_same_right hd k b a (sampleLabel₀ hd) (.inr i) j
        change representativeForm hd k b (.inr (a,i)) (.inr (a,j)) = sameTailForm hd k b i j at h
        simp only [constantForm, representativeBase, ite_true, h, zeroSumForm]
        ring
      · simp only [constantForm, representativeBase, he, ite_false,
          representative_distinct hd k b he, zeroSumForm]
        ring

/-- A proof of the fifteen packed phase matrices gives the concrete family directly. -/
theorem fam2_main_of_representative_forms {d : ℕ} [NeZero d] (hd : 2^20 ≤ d)
    (blocks : ∀ k b, (representativeForm (show 6 ≤ d by omega) k b).PosSemidef) :
    WernerStage8.MainA d (WernerPeak11.alphaFam2 d) ∧
      WernerStage8.MainB d (WernerPeak11.alphaFam2 d) := by
  let w (k : Fin 3) (b : Fin 5) (i : Fin (Fintype.card (RepresentativeIndex d b))) :=
    representativeWord ((repLabels_le_four b).trans (by omega)) k ((Fintype.equivFin _).symm i)
  apply WernerStage11.fam2_main_of_phase_blocks hd w
  · intro k b x hx
    obtain ⟨i,hi⟩ := representative_word_cover (show 4 ≤ d by omega) k b x hx
    exact ⟨Fintype.equivFin _ i, by simpa [w] using hi⟩
  · intro k b
    exact (blocks k b).submatrix (Fintype.equivFin (RepresentativeIndex d b)).symm

#print axioms representative_block_entries
#print axioms fam2_main_of_representative_forms

end WernerStage12



