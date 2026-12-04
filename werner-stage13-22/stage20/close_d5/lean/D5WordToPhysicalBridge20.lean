module

public import D5HistoricalLeftChoiPositive19
public import D5HistoricalRightChoiPositive19
public import D5HistoricalWordSourceImage19
import all D5HistoricalLocalChoi19
import all D5HistoricalLinearAction19
import all D5SourceSupport19
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Matrix WernerStage18
open scoped BigOperators ComplexOrder Complex.SMul

namespace WernerStage19

abbrev D5RectangularOutput := Fin 5 × Fin 5
abbrev D5RectangularIndex := (Fin 25 × Fin 25) × D5RectangularOutput
abbrev D5RectangularMatrix := Matrix D5RectangularIndex D5RectangularIndex ℂ

abbrev d5RectangularInputPair := (finProdFinEquiv (m := 5) (n := 5)).symm

def d5RectangularLocalOrder : (Fin 25 × Fin 5) ≃ (Fin 3 → Fin 5) where
  toFun x := ![(d5RectangularInputPair x.1).1, (d5RectangularInputPair x.1).2, x.2]
  invFun x := (d5RectangularInputPair.symm (x 0, x 1), x 2)
  left_inv x := Prod.ext (d5RectangularInputPair.symm_apply_apply x.1) rfl
  right_inv x := by
    funext i
    rcases (by decide +kernel : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
    · exact congrArg Prod.fst (d5RectangularInputPair.apply_symm_apply (x 0, x 1))
    · exact congrArg Prod.snd (d5RectangularInputPair.apply_symm_apply (x 0, x 1))
    · rfl

def d5RectangularOutputOrder : D5RectangularOutput ≃ (Fin 2 → Fin 5) where
  toFun x := ![x.1, x.2]
  invFun x := (x 0, x 1)
  left_inv x := Prod.ext rfl rfl
  right_inv x := by
    funext i
    rcases (by decide +kernel : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;> rfl

def d5RectangularWordOrder : D5RectangularIndex ≃ (Fin 6 → Fin 5) where
  toFun x := ![(d5RectangularInputPair x.1.1).1, (d5RectangularInputPair x.1.1).2,
    (d5RectangularInputPair x.1.2).1, (d5RectangularInputPair x.1.2).2, x.2.1, x.2.2]
  invFun x := ((d5RectangularInputPair.symm (x 0, x 1), d5RectangularInputPair.symm (x 2, x 3)), x 4, x 5)
  left_inv x := Prod.ext
    (Prod.ext (d5RectangularInputPair.symm_apply_apply x.1.1) (d5RectangularInputPair.symm_apply_apply x.1.2)) rfl
  right_inv x := by
    funext i
    rcases (by decide +kernel : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) i with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact congrArg Prod.fst (d5RectangularInputPair.apply_symm_apply (x 0, x 1))
    · exact congrArg Prod.snd (d5RectangularInputPair.apply_symm_apply (x 0, x 1))
    · exact congrArg Prod.fst (d5RectangularInputPair.apply_symm_apply (x 2, x 3))
    · exact congrArg Prod.snd (d5RectangularInputPair.apply_symm_apply (x 2, x 3))
    · rfl
    · rfl

def d5RectangularTransposeOrder : D5RectangularIndex ≃ (Fin 6 → Fin 5) :=
  ((Equiv.prodComm (Fin 25) (Fin 25)).prodCongr (Equiv.refl D5RectangularOutput)).trans d5RectangularWordOrder

noncomputable def d5RectangularLeft : Matrix (Fin 25 × Fin 5) (Fin 25 × Fin 5) ℂ :=
  d5HistoricalLeftChoiWord.submatrix d5RectangularLocalOrder d5RectangularLocalOrder

noncomputable def d5RectangularRight : Matrix (Fin 25 × Fin 5) (Fin 25 × Fin 5) ℂ :=
  d5HistoricalRightChoiWord.submatrix d5RectangularLocalOrder d5RectangularLocalOrder

noncomputable def d5RectangularJoint : D5RectangularMatrix :=
  d5HistoricalPhysicalJointWord.submatrix d5RectangularWordOrder d5RectangularWordOrder

noncomputable def d5RectangularLower : D5RectangularMatrix :=
  (d5ProjectedCorrection d5LowerCoordinates).submatrix d5RectangularWordOrder d5RectangularWordOrder

noncomputable def d5RectangularAuxiliary : D5RectangularMatrix := d5RectangularJoint - d5RectangularLower

def d5RectangularInputTranspose (A : D5RectangularMatrix) : D5RectangularMatrix :=
  fun x y => A (y.1, x.2) (x.1, y.2)

theorem d5_rectangular_left_posDef : d5RectangularLeft.PosDef :=
  d5_historical_left_choi_word_posDef.submatrix d5RectangularLocalOrder.injective

theorem d5_rectangular_right_posDef : d5RectangularRight.PosDef :=
  d5_historical_right_choi_word_posDef.submatrix d5RectangularLocalOrder.injective

theorem d5_rectangular_joint_entry (x y : D5RectangularIndex) :
    d5RectangularJoint x y = d5RectangularLeft (x.1.1,x.2.1) (y.1.1,y.2.1) *
      d5RectangularRight (x.1.2,x.2.2) (y.1.2,y.2.2) := by
  let leftSite (i : Fin 3) : Fin 6 := (#[0,1,4] : Array (Fin 6)).getD i.val 0
  let rightSite (i : Fin 3) : Fin 6 := (#[2,3,5] : Array (Fin 6)).getD i.val 0
  have hLeft (z : D5RectangularIndex) :
      d5RectangularWordOrder z ∘ leftSite = d5RectangularLocalOrder (z.1.1,z.2.1) := by
    funext i
    rcases (by decide +kernel : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;> rfl
  have hRight (z : D5RectangularIndex) :
      d5RectangularWordOrder z ∘ rightSite = d5RectangularLocalOrder (z.1.2,z.2.2) := by
    funext i
    rcases (by decide +kernel : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;> rfl
  change d5HistoricalLeftChoiWord (d5RectangularWordOrder x ∘ leftSite) (d5RectangularWordOrder y ∘ leftSite) *
    d5HistoricalRightChoiWord (d5RectangularWordOrder x ∘ rightSite) (d5RectangularWordOrder y ∘ rightSite) = _
  simp only [d5RectangularLeft, d5RectangularRight, Matrix.submatrix_apply, hLeft, hRight]

theorem d5_rectangular_input_transpose_eq (A : D5JointMatrix) :
    d5RectangularInputTranspose (A.submatrix d5RectangularWordOrder d5RectangularWordOrder) =
      (d5StandardInputTranspose A).submatrix d5RectangularTransposeOrder d5RectangularTransposeOrder := by
  apply Matrix.ext
  intro x y
  change A (d5RectangularWordOrder (y.1,x.2)) (d5RectangularWordOrder (x.1,y.2)) =
    A (Sum.elim (d5RectangularTransposeOrder x) (d5RectangularTransposeOrder y) ∘
      d5InputTransposeEndpoint ∘ Sum.inl)
      (Sum.elim (d5RectangularTransposeOrder x) (d5RectangularTransposeOrder y) ∘
      d5InputTransposeEndpoint ∘ Sum.inr)
  congr 1 <;> funext i <;>
    rcases (by decide +kernel : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) i with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem d5_rectangular_source_cup_entry (x : D5RectangularIndex) (u : Fin 2 → Fin 5) :
    d5TwoCupLift (Fin 5) 0 (d5RectangularWordOrder x) u =
      if x.1.1 = x.1.2 ∧ d5RectangularOutputOrder x.2 = u then 1 else 0 := by
  have hi : ((d5RectangularInputPair x.1.2).1 = (d5RectangularInputPair x.1.1).1 ∧
      (d5RectangularInputPair x.1.2).2 = (d5RectangularInputPair x.1.1).2) ↔ x.1.1 = x.1.2 := by
    rw [← Prod.ext_iff]
    exact ⟨fun h => (d5RectangularInputPair.injective h).symm, fun h => congrArg d5RectangularInputPair h.symm⟩
  have ho : x.2.1 = u 0 ∧ x.2.2 = u 1 ↔ d5RectangularOutputOrder x.2 = u := by
    constructor
    · intro h
      funext i
      rcases (by decide +kernel : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
      · exact h.1
      · exact h.2
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
  change labelMatching [(.inl 2,.inl 0),(.inl 3,.inl 1),(.inl 4,.inr 0),(.inl 5,.inr 1)]
      (d5RectangularWordOrder x) u = _
  simp only [labelMatching, labelsAgree_cons, labelsAgree_nil, Sum.elim_inl, Sum.elim_inr, and_true]
  change (if (d5RectangularInputPair x.1.2).1 = (d5RectangularInputPair x.1.1).1 ∧
      (d5RectangularInputPair x.1.2).2 = (d5RectangularInputPair x.1.1).2 ∧
      x.2.1 = u 0 ∧ x.2.2 = u 1 then 1 else 0) = _
  simp only [← and_assoc, hi, ho]

private theorem sum_with_source_cup (f : (Fin 6 → Fin 5) → ℂ) (u : D5RectangularOutput) :
    (∑ x, f x * d5TwoCupLift (Fin 5) 0 x (d5RectangularOutputOrder u)) =
      ∑ p : Fin 25, f (d5RectangularWordOrder ((p,p),u)) := by
  have hReindex : (∑ x, f x * d5TwoCupLift (Fin 5) 0 x (d5RectangularOutputOrder u)) =
      ∑ x : D5RectangularIndex, f (d5RectangularWordOrder x) *
        (if x.1.1 = x.1.2 ∧ x.2 = u then 1 else 0) := by
    refine Fintype.sum_equiv d5RectangularWordOrder.symm _ _ fun x => ?_
    have he := d5_rectangular_source_cup_entry (d5RectangularWordOrder.symm x) (d5RectangularOutputOrder u)
    rw [Equiv.apply_symm_apply] at he ⊢
    simp only [d5RectangularOutputOrder.injective.eq_iff, he]
  have hOutput (p : Fin 25 × Fin 25) :
      (∑ v : D5RectangularOutput, f (d5RectangularWordOrder (p,v)) * (if p.1 = p.2 ∧ v = u then 1 else 0)) =
        if p.1 = p.2 then f (d5RectangularWordOrder (p,u)) else 0 := by
    by_cases hp : p.1 = p.2 <;> simp [hp, mul_ite, Finset.sum_ite_eq']
  rw [hReindex, Fintype.sum_prod_type]
  simp only [hOutput, Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem source_cup_bilinear (A : D5JointMatrix) (u v : D5RectangularOutput) :
    ((d5TwoCupLift (Fin 5) 0)ᴴ * A * d5TwoCupLift (Fin 5) 0)
        (d5RectangularOutputOrder u) (d5RectangularOutputOrder v) =
      ∑ p : Fin 25, ∑ q : Fin 25, A (d5RectangularWordOrder ((p,p),u)) (d5RectangularWordOrder ((q,q),v)) := by
  have hReal (x : Fin 6 → Fin 5) (z : Fin 2 → Fin 5) :
      star (d5TwoCupLift (Fin 5) 0 x z) = d5TwoCupLift (Fin 5) 0 x z := by
    unfold d5TwoCupLift labelMatching
    split <;> simp
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, hReal]
  conv_lhs => enter [2, x]; rw [mul_comm]
  rw [sum_with_source_cup]
  simp only [Matrix.mul_apply]
  simp_rw [sum_with_source_cup]

theorem d5_rectangular_source_kernel (x : D5RectangularIndex) (u : D5RectangularOutput) :
    ∑ p : Fin 25, d5RectangularLower x ((p,p),u) = 0 := by
  let W := d5TwoCupLift (Fin 5) 0
  let H := 1 - d5PhysicalPin
  have hGram : Wᴴ * W = (25 : ℂ) • 1 := by
    apply Matrix.ext
    intro a b
    obtain ⟨a, rfl⟩ := d5RectangularOutputOrder.surjective a
    obtain ⟨b, rfl⟩ := d5RectangularOutputOrder.surjective b
    change (∑ z, star (d5TwoCupLift (Fin 5) 0 z (d5RectangularOutputOrder a)) *
        d5TwoCupLift (Fin 5) 0 z (d5RectangularOutputOrder b)) =
      ((25 : ℂ) • (1 : Matrix (Fin 2 → Fin 5) (Fin 2 → Fin 5) ℂ))
        (d5RectangularOutputOrder a) (d5RectangularOutputOrder b)
    rw [sum_with_source_cup]
    have hba : d5RectangularOutputOrder b = d5RectangularOutputOrder a ↔
        d5RectangularOutputOrder a = d5RectangularOutputOrder b := eq_comm
    by_cases hab : d5RectangularOutputOrder a = d5RectangularOutputOrder b <;>
      simp [d5_rectangular_source_cup_entry, hab, hba, Matrix.one_apply]
  have hScale : (25 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by decide +kernel : (25 : Nat) ≠ 0)
  have hFix : d5PhysicalPin * W = W := by
    rw [d5_physical_pin_factor, Matrix.smul_mul, Matrix.mul_assoc, hGram, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, inv_mul_cancel₀ hScale, one_smul]
  have hZero : H * W = 0 := by
    dsimp only [H]
    rw [Matrix.sub_mul, Matrix.one_mul, hFix, sub_self]
  have hKernel : d5ProjectedCorrection d5LowerCoordinates * W = 0 := by
    change (H * d5LowerCoordinates * H) * W = 0
    rw [Matrix.mul_assoc, hZero, Matrix.mul_zero]
  have h := congrArg (fun A : Matrix (Fin 6 → Fin 5) (Fin 2 → Fin 5) ℂ =>
    A (d5RectangularWordOrder x) (d5RectangularOutputOrder u))
      hKernel
  change ((d5ProjectedCorrection d5LowerCoordinates) * d5TwoCupLift (Fin 5) 0)
      (d5RectangularWordOrder x) (d5RectangularOutputOrder u) = _ at h
  simpa only [Matrix.mul_apply, sum_with_source_cup, Matrix.zero_apply, d5RectangularLower,
    Matrix.submatrix_apply] using h

theorem d5_rectangular_source_image (u v : D5RectangularOutput) :
    (∑ p : Fin 25, ∑ q : Fin 25, d5RectangularJoint ((p,p),u) ((q,q),v)) =
      ((41678915802602940841663334726 : ℂ) / d5PTScale) * (if u = v then 1 else 0) +
      ((-8394579013044595978728468234 : ℂ) / d5PTScale) * (if u = (v.2,v.1) then 1 else 0) := by
  have h := congrArg (fun A : Matrix (Fin 2 → Fin 5) (Fin 2 → Fin 5) ℂ =>
    A (d5RectangularOutputOrder u) (d5RectangularOutputOrder v)) d5_historical_word_source_image
  change ((d5TwoCupLift (Fin 5) 0)ᴴ * d5HistoricalPhysicalJointWord * d5TwoCupLift (Fin 5) 0)
    (d5RectangularOutputOrder u) (d5RectangularOutputOrder v) = _ at h
  rw [source_cup_bilinear] at h
  have hSwap : (u.1 = v.2 ∧ u.2 = v.1) ↔ u = (v.2,v.1) :=
    ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  have hWordSwap : d5HistoricalSourceSwapWord
      (d5RectangularOutputOrder u) (d5RectangularOutputOrder v) =
        (if u = (v.2,v.1) then 1 else 0) := by
    change (if u.1 = v.2 ∧ u.2 = v.1 then (1 : ℂ) else 0) = _
    simp only [hSwap]
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hWordSwap,
    d5RectangularOutputOrder.injective.eq_iff, Matrix.submatrix_apply, d5RectangularJoint] using h

#print axioms d5_rectangular_left_posDef
#print axioms d5_rectangular_right_posDef
#print axioms d5_rectangular_joint_entry
#print axioms d5_rectangular_input_transpose_eq
#print axioms d5_rectangular_source_kernel
#print axioms d5_rectangular_source_image

end WernerStage19

