import Challenge

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage12

open WernerStage7 (transposeInput)

variable {I O E : Type*} [Fintype E]

/-- Select a fixed value of the output register to be discarded. -/
def outputSection (e : E) (p : I × O) : I × (O × E) := (p.1, p.2, e)

noncomputable def outputTrace (J : Matrix (I × (O × E)) (I × (O × E)) ℂ) :
    Matrix (I × O) (I × O) ℂ :=
  ∑ e : E, J.submatrix (outputSection e) (outputSection e)

private theorem outputTrace_add (J Q : Matrix (I × (O × E)) (I × (O × E)) ℂ) :
    outputTrace (J + Q) = outputTrace J + outputTrace Q := by
  ext p q
  simp only [outputTrace, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.add_apply,
    Finset.sum_add_distrib]

private theorem outputTrace_sub (J Q : Matrix (I × (O × E)) (I × (O × E)) ℂ) :
    outputTrace (J - Q) = outputTrace J - outputTrace Q := by
  ext p q
  simp only [outputTrace, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.sub_apply,
    Finset.sum_sub_distrib]

theorem outputTrace_transposeInput (Q : Matrix (I × (O × E)) (I × (O × E)) ℂ) :
    outputTrace (transposeInput Q) = transposeInput (outputTrace Q) := by
  ext p q
  simp only [outputTrace, Matrix.sum_apply, Matrix.submatrix_apply, transposeInput, outputSection]

theorem outputTrace_posSemidef {J : Matrix (I × (O × E)) (I × (O × E)) ℂ}
    (hJ : J.PosSemidef) : (outputTrace J).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun e _ => hJ.submatrix (outputSection e)

/-- The three cones and the input-source equations survive tracing an output register. -/
theorem outputTrace_preserves_appendix [Fintype I]
    {J Q : Matrix (I × (O × E)) (I × (O × E)) ℂ} (source : I → ℂ)
    (hplus : (J + Q).PosSemidef) (hminus : (J - Q).PosSemidef)
    (hpt : (transposeInput Q).PosSemidef)
    (hsource : ∀ (p : I × (O × E)) (y : O × E),
      ∑ i : I, (J - Q) p (i, y) * source i = 0) :
    (outputTrace J + outputTrace Q).PosSemidef ∧
    (outputTrace J - outputTrace Q).PosSemidef ∧
    (transposeInput (outputTrace Q)).PosSemidef ∧
    ∀ (p : I × O) (y : O), ∑ i : I, (outputTrace J - outputTrace Q) p (i, y) * source i = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← outputTrace_add]
    exact outputTrace_posSemidef hplus
  · rw [← outputTrace_sub]
    exact outputTrace_posSemidef hminus
  · rw [← outputTrace_transposeInput]
    exact outputTrace_posSemidef hpt
  · intro p y
    rw [← outputTrace_sub]
    simp only [outputTrace, Matrix.sum_apply, Matrix.submatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [outputSection, hsource, Finset.sum_const_zero]

#print axioms outputTrace_preserves_appendix

end WernerStage12
