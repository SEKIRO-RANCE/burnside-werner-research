module

public import D5HistoricalRegularChecked19
public import D5HistoricalTwoRegularPSD19
public import D5CoordinateConeGluing19
public import CupFiltration22
public import D5HistoricalPhysicalCoefficients19
import all D5PhysicalCross19
public import D5PhysicalCupRegularAction19
public import D5UpperQuadratic18
public import D5LowerQuadratic18
public import D5PTQuadratic18
import all D5CupLayer1UpperCoreGramRows18
import all D5CupLayer1LowerGramRows18
import all D5CupLayer1PTGramRows18

public section

open Matrix WernerStage18
open scoped BigOperators ComplexOrder

namespace WernerStage19

private theorem d5_one_relative_historical_entry (c : Fin 3) (i j : Fin 48) :
    d5OneHistoricalEntry c i j = d5OneHistoricalCoefficient c (d5CupPlacementIndex 6 i)
      (d5CupPlacementIndex 6 j) (d5OneRelativeIndex (d5CupPermutationIndex 8 i) (d5CupPermutationIndex 8 j)) := by
  have hp (k : Fin 48) : Fin.ofNat 8 (k.val / 6) = d5CupPlacementIndex 6 k := by
    apply Fin.ext
    change k.val / 6 % 8 = k.val / 6
    have hk := k.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hg (k : Fin 48) : Fin.ofNat 6 k.val = d5CupPermutationIndex 8 k := by
    apply Fin.ext
    rfl
  have hr (g h : Fin 6) : d5OneHistoricalRelativeIndex g h = d5OneRelativeIndex g h := rfl
  simpa only [hp, hg, hr] using (d5_one_historical_relative i) j c

private theorem d5_two_relative_historical_entry (c : Fin 3) (i j : Fin 24) :
    d5TwoHistoricalEntry c i j = d5TwoHistoricalCoefficient c (d5CupPlacementIndex 2 i)
      (d5CupPlacementIndex 2 j) (d5TwoRelativeIndex (d5CupPermutationIndex 12 i) (d5CupPermutationIndex 12 j)) := by
  have hp (k : Fin 24) : Fin.ofNat 12 (k.val / 2) = d5CupPlacementIndex 2 k := by
    apply Fin.ext
    change k.val / 2 % 12 = k.val / 2
    have hk := k.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hg (k : Fin 24) : Fin.ofNat 2 k.val = d5CupPermutationIndex 12 k := by
    apply Fin.ext
    rfl
  have hr (g h : Fin 2) : d5TwoHistoricalRelativeIndex g h = d5TwoRelativeIndex g h := rfl
  simpa only [hp, hg, hr] using (d5_two_historical_relative i) j c

private theorem regular_nonneg_under_equiv {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A : Matrix n n ℂ) (B : Matrix m m ℂ) (he : ∀ i j, A (e i) (e j) = B i j)
    (hB : ∀ z : m → ℂ, 0 ≤ (star z ⬝ᵥ (B *ᵥ z)).re) (z : n → ℂ) :
    0 ≤ (star z ⬝ᵥ (A *ᵥ z)).re := by
  have hA : A = B.submatrix e.symm e.symm := by
    apply Matrix.ext
    intro x y
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using he i j
  rw [hA, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, dotProduct_comp_equiv_symm]
  exact hB (z ∘ e)

private theorem positive_cups_of_historical_entries (c : Fin 3) (D : Nat) (v : Array Int) (hD : D ≠ 0)
    (hOne : ∀ z : Fin 48 → ℂ, 0 ≤ (star z ⬝ᵥ ((fun i j =>
      (d5OneHistoricalEntry c i j : ℂ) / d5OneHistoricalScale c :
        Matrix (Fin 48) (Fin 48) ℂ) *ᵥ z)).re)
    (hTwo : Matrix.PosSemidef (fun i j : Fin 24 => (d5TwoHistoricalEntry c i j : ℂ) /
      (d5TwoHistoricalScale c : ℂ)))
    (h₁ : ∀ (a b : Fin 8) (r : Fin 6), d5RawOneRegularNumerator v a b r * (d5OneHistoricalScale c : Int) =
      d5OneHistoricalCoefficient c a b r * (D : Int))
    (h₂ : ∀ (a b : Fin 12) (r : Fin 2), d5RawTwoRegularNumerator v a b r * (d5TwoHistoricalScale c : Int) =
      d5TwoHistoricalCoefficient c a b r * (D : Int)) : D5PositiveCupForms (d5CoordinateExpansion D v) := by
  have hScale₁ : ∀ c : Fin 3, d5OneHistoricalScale c ≠ 0 := by decide +kernel
  have hScale₂ : ∀ c : Fin 3, d5TwoHistoricalScale c ≠ 0 := by decide +kernel
  constructor
  · apply d5_one_cup_layer_nonneg_of_regular D v
    apply regular_nonneg_under_equiv d5OneCupRegularIndex _ _ _ hOne
    intro i j
    rw [d5_one_indexed_regular_entry, d5_one_relative_historical_entry]
    apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hD) (Nat.cast_ne_zero.mpr (hScale₁ c))).mpr
    simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (fun t : Int => (t : ℂ)) (h₁ _ _ _)
  · apply d5_two_cup_layer_nonneg_of_regular D v
    apply regular_nonneg_under_equiv d5TwoCupRegularIndex _ _ _ (fun z =>
      (Complex.nonneg_iff.mp (hTwo.dotProduct_mulVec_nonneg z)).1)
    intro i j
    rw [d5_two_indexed_regular_entry, d5_two_relative_historical_entry]
    apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hD) (Nat.cast_ne_zero.mpr (hScale₂ c))).mpr
    simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (fun t : Int => (t : ℂ)) (h₂ _ _ _)

private theorem integer_tree_sum_eq_sum {R : Type} [AddCommMonoid R] (f : Nat → R)
    (height start : Nat) : integerTreeSum f height start = ∑ i ∈ Finset.range (2 ^ height), f (start + i) := by
  induction height generalizing start with
  | zero => simp [integerTreeSum]
  | succ h ih =>
    simp only [integerTreeSum, ih, pow_succ, Nat.mul_two, Finset.sum_range_add, Nat.add_assoc]

private theorem sum24 (f : Fin 24 → Int) :
    integerTreeSum (fun i => if h : i < 24 then f ⟨i,h⟩ else 0) 5 0 = ∑ i, f i := by
  rw [integer_tree_sum_eq_sum]
  simp only [Nat.zero_add]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by decide : 24 ≤ 2^5))]
  · exact (Finset.sum_fin_eq_sum_range _).symm
  · intro i _ hi
    rw [Finset.mem_range] at hi
    simp only [dite_eq_right hi]

private theorem historical_two_ldl_psd (A L : Fin 24 → Fin 24 → Int) (p : Fin 24 → Int)
    (s : Int) (den : Nat) (hs : 0 < s) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, (List.finRange 24).all (fun j => decide (s * A i j = integerTreeSum
      (fun k => if hk : k < 24 then L i ⟨k,hk⟩ * p ⟨k,hk⟩ * L j ⟨k,hk⟩ else 0) 5 0)) = true) :
    Matrix.PosSemidef (fun i j : Fin 24 => (A i j : ℂ) / (den : ℂ)) := by
  apply int_ldl_posSemidef A L p s den hs hp
  intro i j
  have hentry := of_decide_eq_true (List.all_eq_true.mp (h i) j (List.mem_finRange j))
  rw [hentry]
  exact sum24 (fun k => L i k * p k * L j k)

private theorem cone_psd (C : D5JointMatrix)
    (hC : C.IsHermitian) (hCross : D5CupCrossZero C)
    (zeroLayer : ∀ x : (Fin 6 → Fin 5) → ℂ,
      (∀ i : Fin 8, (d5OneCupLift (Fin 5) i)ᴴ *ᵥ x = 0) →
      0 ≤ (star x ⬝ᵥ (C *ᵥ x)).re)
    (cups : D5PositiveCupForms C) : C.PosSemidef :=
  WernerStage22.posSemidef_of_three_cup_layers (d5OneCupLift (Fin 5)) (d5ResidualLift (Fin 5))
    (d5TwoCupLift (Fin 5)) d5NestedCup d5_cup_lifts_compose C hC hCross.1 hCross.2
    zeroLayer cups.1 cups.2

theorem d5_upper_coordinates_psd22 : d5UpperCoordinates.PosSemidef := by
  refine cone_psd _ d5_coordinate_cones_hermitian.1 d5_upper_coordinates_cross_zero.1
    d5_upper_zero_cup_nonneg ?_
  exact positive_cups_of_historical_entries 0 _ _ (by decide +kernel)
    d5_upper_one_cup_regular_nonneg.2
    (historical_two_ldl_psd _ _ _ _ _ (by decide +kernel) (by decide +kernel) d5_two_historical_upper_factor)
    (d5_historical_one_physical_coefficients 0) (d5_historical_two_physical_coefficients 0)

theorem d5_lower_coordinates_psd22 : d5LowerCoordinates.PosSemidef := by
  refine cone_psd _ d5_coordinate_cones_hermitian.2.1 d5_lower_coordinates_cross_zero.1
    d5_lower_zero_cup_nonneg ?_
  exact positive_cups_of_historical_entries 1 _ _ (by decide +kernel)
    d5_lower_one_cup_regular_nonneg.2
    (historical_two_ldl_psd _ _ _ _ _ (by decide +kernel) (by decide +kernel) d5_two_historical_lower_factor)
    (d5_historical_one_physical_coefficients 1) (d5_historical_two_physical_coefficients 1)

theorem d5_pt_coordinates_psd22 : d5InputPTCoordinates.PosSemidef := by
  refine cone_psd _ d5_coordinate_cones_hermitian.2.2 d5_input_pt_coordinates_cross_zero.1
    d5_pt_zero_cup_nonneg ?_
  exact positive_cups_of_historical_entries 2 _ _ (by decide +kernel)
    d5_pt_one_cup_regular_nonneg.2
    (historical_two_ldl_psd _ _ _ _ _ (by decide +kernel) (by decide +kernel) d5_two_historical_pt_factor)
    (d5_historical_one_physical_coefficients 2) (d5_historical_two_physical_coefficients 2)

#print axioms d5_upper_coordinates_psd22
#print axioms d5_lower_coordinates_psd22
#print axioms d5_pt_coordinates_psd22

end WernerStage19

