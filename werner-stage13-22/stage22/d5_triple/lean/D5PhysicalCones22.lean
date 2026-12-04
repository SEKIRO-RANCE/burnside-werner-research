module

public import D5WordToPhysicalBridge20
public import D5IndependentCoordinateCones22
import all D5HistoricalProjectedCones19
import Mathlib.Tactic.Abel

public section

open Matrix WernerStage18
open scoped ComplexOrder

namespace WernerStage19

noncomputable def d5RectangularPin : D5RectangularMatrix :=
  d5PhysicalPin.submatrix d5RectangularWordOrder d5RectangularWordOrder

theorem d5_rectangular_upper_psd :
    (d5RectangularJoint + d5RectangularAuxiliary).PosSemidef := by
  have h : (d5HistoricalPhysicalJointWord +
      (d5HistoricalPhysicalJointWord - d5ProjectedCorrection d5LowerCoordinates)).PosSemidef := by
    rw [← d5_historical_joint_word_eq_local_product, d5_lower_projected_coordinates]
    have he : d5HistoricalJointCoordinates +
        (d5HistoricalJointCoordinates - (d5LowerCoordinates - d5PhysicalPin)) =
        (2 : ℂ) • d5HistoricalJointCoordinates - d5LowerCoordinates + d5PhysicalPin := by
      rw [two_smul]
      abel
    rw [he, ← d5_upper_coordinates_eq_joint_lower]
    exact d5_upper_coordinates_psd22
  exact h.submatrix d5RectangularWordOrder

theorem d5_rectangular_lower_shifted_psd :
    (d5RectangularLower + d5RectangularPin).PosSemidef := by
  have h : (d5ProjectedCorrection d5LowerCoordinates + d5PhysicalPin).PosSemidef := by
    rw [d5_lower_projected_coordinates, sub_add_cancel]
    exact d5_lower_coordinates_psd22
  exact h.submatrix d5RectangularWordOrder

theorem d5_rectangular_lower_psd : d5RectangularLower.PosSemidef := by
  let H := 1 - d5PhysicalPin
  have hH : Hᴴ = H := by
    dsimp only [H]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, d5_source_pin_hermitian.eq]
  have h : (d5ProjectedCorrection d5LowerCoordinates).PosSemidef := by
    change (H * d5LowerCoordinates * H).PosSemidef
    simpa only [hH] using d5_lower_coordinates_psd22.conjTranspose_mul_mul_same H
  exact h.submatrix d5RectangularWordOrder

theorem d5_rectangular_partial_psd :
    (d5RectangularInputTranspose d5RectangularAuxiliary).PosSemidef := by
  have h : (d5StandardInputTranspose
      (d5HistoricalPhysicalJointWord - d5ProjectedCorrection d5LowerCoordinates)).PosSemidef := by
    rw [← d5_historical_joint_word_eq_local_product, d5_lower_projected_coordinates]
    have he : d5HistoricalJointCoordinates - (d5LowerCoordinates - d5PhysicalPin) =
        d5HistoricalJointCoordinates - d5LowerCoordinates + d5PhysicalPin := by abel
    rw [he, d5_input_pt_coordinates_eq_joint_lower]
    exact d5_pt_coordinates_psd22
  change (d5RectangularInputTranspose ((d5HistoricalPhysicalJointWord -
    d5ProjectedCorrection d5LowerCoordinates).submatrix d5RectangularWordOrder
      d5RectangularWordOrder)).PosSemidef
  rw [d5_rectangular_input_transpose_eq]
  exact h.submatrix d5RectangularTransposeOrder

#print axioms d5_rectangular_upper_psd
#print axioms d5_rectangular_lower_shifted_psd
#print axioms d5_rectangular_lower_psd
#print axioms d5_rectangular_partial_psd

end WernerStage19

