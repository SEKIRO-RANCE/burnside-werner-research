import Fam2EntryTactic

namespace WernerStage12
open WernerStage7 (Four appendixSite)
open scoped ComplexOrder

set_option maxHeartbeats 0
set_option maxRecDepth 4096

private theorem rep0_col0_row_0 (u : ℝ) :
    (u : ℂ)^2 * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 7, 9, 11, 12, 13, 14, 8, 10, 12, 15, 14, 16]) + (1 - (1 : ℂ)*(u : ℂ)^2) * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 6, 7, 9, 8, 10]) = 0 := by
  solve_fam2_entry

private theorem rep0_col0_row_1 (u : ℝ) :
    (u : ℂ)^2 * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [3, 4, 9, 13, 10, 14]) + (1 - (1 : ℂ)*(u : ℂ)^2) * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [9, 10] + (u : ℂ)^2 * (scaledEvaluation u 1 [9, 12, 10, 15] - scaledEvaluation u 1 [9, 10])) = 0 := by
  solve_fam2_entry

private theorem rep0_col0_row_2 (u : ℝ) :
    (u : ℂ)^2 * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [2, 3, 7, 14, 8, 16]) + (1 - (1 : ℂ)*(u : ℂ)^2) * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [7, 8] + (u : ℂ)^2 * (scaledEvaluation u 1 [7, 11, 8, 12] - scaledEvaluation u 1 [7, 8])) = 0 := by
  solve_fam2_entry

private theorem rep0_col0_row_3 (u : ℝ) :
    (u : ℂ)^2 * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 6, 7, 8, 9, 10]) + (1 - (1 : ℂ)*(u : ℂ)^2) * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 6] + (u : ℂ)^2 * (scaledEvaluation u 1 [0, 1, 5, 6] - scaledEvaluation u 1 [5, 6])) = 0 := by
  solve_fam2_entry

theorem constSmall_rep0_col0 (u : ℝ) (i : BlockCoreTail 0) :
    (u : ℂ)^2 * constSmall u 1 0 i (Sum.inl 0) +
      (1 - (1 : ℂ)*(u : ℂ)^2) * constSmall u 1 0 i (Sum.inr 2) = 0 := by
  rcases i with i | i <;> fin_cases i
  · change (u : ℂ)^2 * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(0,0)) : Four 3) ((0,0),(0,0))) + (1 - (1 : ℂ)*(u : ℂ)^2) * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(0,0)) : Four 3) ((1,1),(0,0))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,0),(0,0)) : Four 3) ((0,0),(0,0)) = [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 7, 9, 11, 12, 13, 14, 8, 10, 12, 15, 14, 16] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,0),(0,0)) : Four 3) ((1,1),(0,0)) = [5, 6, 7, 9, 8, 10] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1] using rep0_col0_row_0 u
  · change (u : ℂ)^2 * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,1),(0,1)) : Four 3) ((0,0),(0,0))) + (1 - (1 : ℂ)*(u : ℂ)^2) * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,1),(0,1)) : Four 3) ((2,2),(0,0)) + (u : ℂ)^2 * (scaledSmall u 1 (((0,1),(0,1)) : Four 3) ((1,1),(0,0)) - scaledSmall u 1 (((0,1),(0,1)) : Four 3) ((2,2),(0,0)))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,1),(0,1)) : Four 3) ((0,0),(0,0)) = [3, 4, 9, 13, 10, 14] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,1),(0,1)) : Four 3) ((2,2),(0,0)) = [9, 10] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,1),(0,1)) : Four 3) ((1,1),(0,0)) = [9, 12, 10, 15] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep0_col0_row_1 u
  · change (u : ℂ)^2 * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,1),(1,0)) : Four 3) ((0,0),(0,0))) + (1 - (1 : ℂ)*(u : ℂ)^2) * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,1),(1,0)) : Four 3) ((2,2),(0,0)) + (u : ℂ)^2 * (scaledSmall u 1 (((0,1),(1,0)) : Four 3) ((1,1),(0,0)) - scaledSmall u 1 (((0,1),(1,0)) : Four 3) ((2,2),(0,0)))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,1),(1,0)) : Four 3) ((0,0),(0,0)) = [2, 3, 7, 14, 8, 16] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,1),(1,0)) : Four 3) ((2,2),(0,0)) = [7, 8] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,1),(1,0)) : Four 3) ((1,1),(0,0)) = [7, 11, 8, 12] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep0_col0_row_2 u
  · change (u : ℂ)^2 * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(0,0)) : Four 3) ((0,0),(0,0))) + (1 - (1 : ℂ)*(u : ℂ)^2) * ((1 - (1 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(0,0)) : Four 3) ((2,2),(0,0)) + (u : ℂ)^2 * (scaledSmall u 1 (((1,1),(0,0)) : Four 3) ((1,1),(0,0)) - scaledSmall u 1 (((1,1),(0,0)) : Four 3) ((2,2),(0,0)))) = 0
    have h0 : activeTerms (appendixSite 1) (((1,1),(0,0)) : Four 3) ((0,0),(0,0)) = [5, 6, 7, 8, 9, 10] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((1,1),(0,0)) : Four 3) ((2,2),(0,0)) = [5, 6] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((1,1),(0,0)) : Four 3) ((1,1),(0,0)) = [0, 1, 5, 6] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep0_col0_row_3 u
#print axioms constSmall_rep0_col0

private theorem rep1_col0_row_0 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [0, 2, 5, 7, 7, 11]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 10, 7, 14])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 7]) = 0 := by
  solve_fam2_entry

private theorem rep1_col0_row_1 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [1, 3, 6, 8, 9, 12]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 9, 9, 13])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 9]) = 0 := by
  solve_fam2_entry

private theorem rep1_col0_row_2 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [8, 10, 12, 15, 14, 16]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [3, 4, 8, 10])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [8, 10]) = 0 := by
  solve_fam2_entry

private theorem rep1_col0_row_3 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [2, 3, 7, 9]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [7, 9, 11, 12, 13, 14])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [7, 9]) = 0 := by
  solve_fam2_entry

private theorem rep1_col0_row_4 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 7, 10, 14]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [0, 4, 5, 10, 10, 15])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 10]) = 0 := by
  solve_fam2_entry

private theorem rep1_col0_row_5 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 8, 8, 16]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [1, 3, 6, 9, 8, 12])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 8]) = 0 := by
  solve_fam2_entry

private theorem rep1_col0_row_6 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [3, 9]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [9, 13])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [9] + (u : ℂ)^2 * (scaledEvaluation u 1 [9, 12] - scaledEvaluation u 1 [9])) = 0 := by
  solve_fam2_entry

private theorem rep1_col0_row_7 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [2, 7]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [7, 14])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [7] + (u : ℂ)^2 * (scaledEvaluation u 1 [7, 11] - scaledEvaluation u 1 [7])) = 0 := by
  solve_fam2_entry

private theorem rep1_col0_row_8 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [10, 14]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [4, 10])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [10] + (u : ℂ)^2 * (scaledEvaluation u 1 [10, 15] - scaledEvaluation u 1 [10])) = 0 := by
  solve_fam2_entry

private theorem rep1_col0_row_9 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [8, 16]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [3, 8])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [8] + (u : ℂ)^2 * (scaledEvaluation u 1 [8, 12] - scaledEvaluation u 1 [8])) = 0 := by
  solve_fam2_entry

private theorem rep1_col0_row_10 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 7]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 10])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5] + (u : ℂ)^2 * (scaledEvaluation u 1 [0, 5] - scaledEvaluation u 1 [5])) = 0 := by
  solve_fam2_entry

private theorem rep1_col0_row_11 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 8]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 9])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6] + (u : ℂ)^2 * (scaledEvaluation u 1 [1, 6] - scaledEvaluation u 1 [6])) = 0 := by
  solve_fam2_entry

theorem constSmall_rep1_col0 (u : ℝ) (i : BlockCoreTail 1) :
    (u : ℂ)^2 * (constSmall u 1 1 i (Sum.inl 0) + constSmall u 1 1 i (Sum.inl 4)) +
      (1 - (2 : ℂ)*(u : ℂ)^2) * constSmall u 1 1 i (Sum.inr 4) = 0 := by
  rcases i with i | i <;> fin_cases i
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(0,1)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(0,1)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(0,1)) : Four 4) ((2,2),(0,1))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,0),(0,1)) : Four 4) ((0,0),(0,1)) = [0, 2, 5, 7, 7, 11] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,0),(0,1)) : Four 4) ((1,1),(0,1)) = [5, 10, 7, 14] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,0),(0,1)) : Four 4) ((2,2),(0,1)) = [5, 7] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col0_row_0 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(1,0)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(1,0)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(1,0)) : Four 4) ((2,2),(0,1))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,0),(1,0)) : Four 4) ((0,0),(0,1)) = [1, 3, 6, 8, 9, 12] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,0),(1,0)) : Four 4) ((1,1),(0,1)) = [6, 9, 9, 13] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,0),(1,0)) : Four 4) ((2,2),(0,1)) = [6, 9] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col0_row_1 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,0),(0,0)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,0),(0,0)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,0),(0,0)) : Four 4) ((2,2),(0,1))) = 0
    have h0 : activeTerms (appendixSite 1) (((1,0),(0,0)) : Four 4) ((0,0),(0,1)) = [8, 10, 12, 15, 14, 16] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((1,0),(0,0)) : Four 4) ((1,1),(0,1)) = [3, 4, 8, 10] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((1,0),(0,0)) : Four 4) ((2,2),(0,1)) = [8, 10] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col0_row_2 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,1),(1,1)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,1),(1,1)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,1),(1,1)) : Four 4) ((2,2),(0,1))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,1),(1,1)) : Four 4) ((0,0),(0,1)) = [2, 3, 7, 9] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,1),(1,1)) : Four 4) ((1,1),(0,1)) = [7, 9, 11, 12, 13, 14] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,1),(1,1)) : Four 4) ((2,2),(0,1)) = [7, 9] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col0_row_3 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(0,1)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(0,1)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(0,1)) : Four 4) ((2,2),(0,1))) = 0
    have h0 : activeTerms (appendixSite 1) (((1,1),(0,1)) : Four 4) ((0,0),(0,1)) = [5, 7, 10, 14] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((1,1),(0,1)) : Four 4) ((1,1),(0,1)) = [0, 4, 5, 10, 10, 15] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((1,1),(0,1)) : Four 4) ((2,2),(0,1)) = [5, 10] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col0_row_4 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(1,0)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(1,0)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(1,0)) : Four 4) ((2,2),(0,1))) = 0
    have h0 : activeTerms (appendixSite 1) (((1,1),(1,0)) : Four 4) ((0,0),(0,1)) = [6, 8, 8, 16] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((1,1),(1,0)) : Four 4) ((1,1),(0,1)) = [1, 3, 6, 9, 8, 12] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((1,1),(1,0)) : Four 4) ((2,2),(0,1)) = [6, 8] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col0_row_5 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(1,2)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(1,2)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(1,2)) : Four 4) ((3,3),(0,1)) + (u : ℂ)^2 * (scaledSmall u 1 (((0,2),(1,2)) : Four 4) ((2,2),(0,1)) - scaledSmall u 1 (((0,2),(1,2)) : Four 4) ((3,3),(0,1)))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,2),(1,2)) : Four 4) ((0,0),(0,1)) = [3, 9] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,2),(1,2)) : Four 4) ((1,1),(0,1)) = [9, 13] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,2),(1,2)) : Four 4) ((3,3),(0,1)) = [9] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((0,2),(1,2)) : Four 4) ((2,2),(0,1)) = [9, 12] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col0_row_6 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(2,1)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(2,1)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(2,1)) : Four 4) ((3,3),(0,1)) + (u : ℂ)^2 * (scaledSmall u 1 (((0,2),(2,1)) : Four 4) ((2,2),(0,1)) - scaledSmall u 1 (((0,2),(2,1)) : Four 4) ((3,3),(0,1)))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,2),(2,1)) : Four 4) ((0,0),(0,1)) = [2, 7] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,2),(2,1)) : Four 4) ((1,1),(0,1)) = [7, 14] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,2),(2,1)) : Four 4) ((3,3),(0,1)) = [7] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((0,2),(2,1)) : Four 4) ((2,2),(0,1)) = [7, 11] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col0_row_7 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(0,2)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(0,2)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(0,2)) : Four 4) ((3,3),(0,1)) + (u : ℂ)^2 * (scaledSmall u 1 (((1,2),(0,2)) : Four 4) ((2,2),(0,1)) - scaledSmall u 1 (((1,2),(0,2)) : Four 4) ((3,3),(0,1)))) = 0
    have h0 : activeTerms (appendixSite 1) (((1,2),(0,2)) : Four 4) ((0,0),(0,1)) = [10, 14] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((1,2),(0,2)) : Four 4) ((1,1),(0,1)) = [4, 10] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((1,2),(0,2)) : Four 4) ((3,3),(0,1)) = [10] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((1,2),(0,2)) : Four 4) ((2,2),(0,1)) = [10, 15] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col0_row_8 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(2,0)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(2,0)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(2,0)) : Four 4) ((3,3),(0,1)) + (u : ℂ)^2 * (scaledSmall u 1 (((1,2),(2,0)) : Four 4) ((2,2),(0,1)) - scaledSmall u 1 (((1,2),(2,0)) : Four 4) ((3,3),(0,1)))) = 0
    have h0 : activeTerms (appendixSite 1) (((1,2),(2,0)) : Four 4) ((0,0),(0,1)) = [8, 16] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((1,2),(2,0)) : Four 4) ((1,1),(0,1)) = [3, 8] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((1,2),(2,0)) : Four 4) ((3,3),(0,1)) = [8] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((1,2),(2,0)) : Four 4) ((2,2),(0,1)) = [8, 12] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col0_row_9 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(0,1)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(0,1)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(0,1)) : Four 4) ((3,3),(0,1)) + (u : ℂ)^2 * (scaledSmall u 1 (((2,2),(0,1)) : Four 4) ((2,2),(0,1)) - scaledSmall u 1 (((2,2),(0,1)) : Four 4) ((3,3),(0,1)))) = 0
    have h0 : activeTerms (appendixSite 1) (((2,2),(0,1)) : Four 4) ((0,0),(0,1)) = [5, 7] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((2,2),(0,1)) : Four 4) ((1,1),(0,1)) = [5, 10] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((2,2),(0,1)) : Four 4) ((3,3),(0,1)) = [5] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((2,2),(0,1)) : Four 4) ((2,2),(0,1)) = [0, 5] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col0_row_10 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(1,0)) : Four 4) ((0,0),(0,1))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(1,0)) : Four 4) ((1,1),(0,1)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(1,0)) : Four 4) ((3,3),(0,1)) + (u : ℂ)^2 * (scaledSmall u 1 (((2,2),(1,0)) : Four 4) ((2,2),(0,1)) - scaledSmall u 1 (((2,2),(1,0)) : Four 4) ((3,3),(0,1)))) = 0
    have h0 : activeTerms (appendixSite 1) (((2,2),(1,0)) : Four 4) ((0,0),(0,1)) = [6, 8] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((2,2),(1,0)) : Four 4) ((1,1),(0,1)) = [6, 9] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((2,2),(1,0)) : Four 4) ((3,3),(0,1)) = [6] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((2,2),(1,0)) : Four 4) ((2,2),(0,1)) = [1, 6] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col0_row_11 u
#print axioms constSmall_rep1_col0

private theorem rep1_col1_row_0 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [1, 3, 6, 9, 8, 12]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 8, 8, 16])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 8]) = 0 := by
  solve_fam2_entry

private theorem rep1_col1_row_1 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [0, 4, 5, 10, 10, 15]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 7, 10, 14])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 10]) = 0 := by
  solve_fam2_entry

private theorem rep1_col1_row_2 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [7, 9, 11, 12, 13, 14]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [2, 3, 7, 9])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [7, 9]) = 0 := by
  solve_fam2_entry

private theorem rep1_col1_row_3 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [3, 4, 8, 10]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [8, 10, 12, 15, 14, 16])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [8, 10]) = 0 := by
  solve_fam2_entry

private theorem rep1_col1_row_4 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 9, 9, 13]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [1, 3, 6, 8, 9, 12])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 9]) = 0 := by
  solve_fam2_entry

private theorem rep1_col1_row_5 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 10, 7, 14]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [0, 2, 5, 7, 7, 11])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 7]) = 0 := by
  solve_fam2_entry

private theorem rep1_col1_row_6 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [4, 10]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [10, 14])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [10] + (u : ℂ)^2 * (scaledEvaluation u 1 [10, 15] - scaledEvaluation u 1 [10])) = 0 := by
  solve_fam2_entry

private theorem rep1_col1_row_7 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [3, 8]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [8, 16])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [8] + (u : ℂ)^2 * (scaledEvaluation u 1 [8, 12] - scaledEvaluation u 1 [8])) = 0 := by
  solve_fam2_entry

private theorem rep1_col1_row_8 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [9, 13]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [3, 9])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [9] + (u : ℂ)^2 * (scaledEvaluation u 1 [9, 12] - scaledEvaluation u 1 [9])) = 0 := by
  solve_fam2_entry

private theorem rep1_col1_row_9 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [7, 14]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [2, 7])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [7] + (u : ℂ)^2 * (scaledEvaluation u 1 [7, 11] - scaledEvaluation u 1 [7])) = 0 := by
  solve_fam2_entry

private theorem rep1_col1_row_10 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 9]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6, 8])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [6] + (u : ℂ)^2 * (scaledEvaluation u 1 [1, 6] - scaledEvaluation u 1 [6])) = 0 := by
  solve_fam2_entry

private theorem rep1_col1_row_11 (u : ℝ) :
    (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 10]) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5, 7])) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledEvaluation u 1 [5] + (u : ℂ)^2 * (scaledEvaluation u 1 [0, 5] - scaledEvaluation u 1 [5])) = 0 := by
  solve_fam2_entry

theorem constSmall_rep1_col1 (u : ℝ) (i : BlockCoreTail 1) :
    (u : ℂ)^2 * (constSmall u 1 1 i (Sum.inl 1) + constSmall u 1 1 i (Sum.inl 5)) +
      (1 - (2 : ℂ)*(u : ℂ)^2) * constSmall u 1 1 i (Sum.inr 5) = 0 := by
  rcases i with i | i <;> fin_cases i
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(0,1)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(0,1)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(0,1)) : Four 4) ((2,2),(1,0))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,0),(0,1)) : Four 4) ((0,0),(1,0)) = [1, 3, 6, 9, 8, 12] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,0),(0,1)) : Four 4) ((1,1),(1,0)) = [6, 8, 8, 16] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,0),(0,1)) : Four 4) ((2,2),(1,0)) = [6, 8] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col1_row_0 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(1,0)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(1,0)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,0),(1,0)) : Four 4) ((2,2),(1,0))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,0),(1,0)) : Four 4) ((0,0),(1,0)) = [0, 4, 5, 10, 10, 15] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,0),(1,0)) : Four 4) ((1,1),(1,0)) = [5, 7, 10, 14] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,0),(1,0)) : Four 4) ((2,2),(1,0)) = [5, 10] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col1_row_1 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,0),(0,0)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,0),(0,0)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,0),(0,0)) : Four 4) ((2,2),(1,0))) = 0
    have h0 : activeTerms (appendixSite 1) (((1,0),(0,0)) : Four 4) ((0,0),(1,0)) = [7, 9, 11, 12, 13, 14] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((1,0),(0,0)) : Four 4) ((1,1),(1,0)) = [2, 3, 7, 9] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((1,0),(0,0)) : Four 4) ((2,2),(1,0)) = [7, 9] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col1_row_2 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,1),(1,1)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,1),(1,1)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,1),(1,1)) : Four 4) ((2,2),(1,0))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,1),(1,1)) : Four 4) ((0,0),(1,0)) = [3, 4, 8, 10] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,1),(1,1)) : Four 4) ((1,1),(1,0)) = [8, 10, 12, 15, 14, 16] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,1),(1,1)) : Four 4) ((2,2),(1,0)) = [8, 10] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col1_row_3 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(0,1)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(0,1)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(0,1)) : Four 4) ((2,2),(1,0))) = 0
    have h0 : activeTerms (appendixSite 1) (((1,1),(0,1)) : Four 4) ((0,0),(1,0)) = [6, 9, 9, 13] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((1,1),(0,1)) : Four 4) ((1,1),(1,0)) = [1, 3, 6, 8, 9, 12] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((1,1),(0,1)) : Four 4) ((2,2),(1,0)) = [6, 9] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col1_row_4 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(1,0)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(1,0)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,1),(1,0)) : Four 4) ((2,2),(1,0))) = 0
    have h0 : activeTerms (appendixSite 1) (((1,1),(1,0)) : Four 4) ((0,0),(1,0)) = [5, 10, 7, 14] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((1,1),(1,0)) : Four 4) ((1,1),(1,0)) = [0, 2, 5, 7, 7, 11] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((1,1),(1,0)) : Four 4) ((2,2),(1,0)) = [5, 7] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2] using rep1_col1_row_5 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(1,2)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(1,2)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(1,2)) : Four 4) ((3,3),(1,0)) + (u : ℂ)^2 * (scaledSmall u 1 (((0,2),(1,2)) : Four 4) ((2,2),(1,0)) - scaledSmall u 1 (((0,2),(1,2)) : Four 4) ((3,3),(1,0)))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,2),(1,2)) : Four 4) ((0,0),(1,0)) = [4, 10] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,2),(1,2)) : Four 4) ((1,1),(1,0)) = [10, 14] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,2),(1,2)) : Four 4) ((3,3),(1,0)) = [10] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((0,2),(1,2)) : Four 4) ((2,2),(1,0)) = [10, 15] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col1_row_6 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(2,1)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(2,1)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((0,2),(2,1)) : Four 4) ((3,3),(1,0)) + (u : ℂ)^2 * (scaledSmall u 1 (((0,2),(2,1)) : Four 4) ((2,2),(1,0)) - scaledSmall u 1 (((0,2),(2,1)) : Four 4) ((3,3),(1,0)))) = 0
    have h0 : activeTerms (appendixSite 1) (((0,2),(2,1)) : Four 4) ((0,0),(1,0)) = [3, 8] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((0,2),(2,1)) : Four 4) ((1,1),(1,0)) = [8, 16] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((0,2),(2,1)) : Four 4) ((3,3),(1,0)) = [8] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((0,2),(2,1)) : Four 4) ((2,2),(1,0)) = [8, 12] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col1_row_7 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(0,2)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(0,2)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(0,2)) : Four 4) ((3,3),(1,0)) + (u : ℂ)^2 * (scaledSmall u 1 (((1,2),(0,2)) : Four 4) ((2,2),(1,0)) - scaledSmall u 1 (((1,2),(0,2)) : Four 4) ((3,3),(1,0)))) = 0
    have h0 : activeTerms (appendixSite 1) (((1,2),(0,2)) : Four 4) ((0,0),(1,0)) = [9, 13] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((1,2),(0,2)) : Four 4) ((1,1),(1,0)) = [3, 9] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((1,2),(0,2)) : Four 4) ((3,3),(1,0)) = [9] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((1,2),(0,2)) : Four 4) ((2,2),(1,0)) = [9, 12] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col1_row_8 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(2,0)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(2,0)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((1,2),(2,0)) : Four 4) ((3,3),(1,0)) + (u : ℂ)^2 * (scaledSmall u 1 (((1,2),(2,0)) : Four 4) ((2,2),(1,0)) - scaledSmall u 1 (((1,2),(2,0)) : Four 4) ((3,3),(1,0)))) = 0
    have h0 : activeTerms (appendixSite 1) (((1,2),(2,0)) : Four 4) ((0,0),(1,0)) = [7, 14] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((1,2),(2,0)) : Four 4) ((1,1),(1,0)) = [2, 7] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((1,2),(2,0)) : Four 4) ((3,3),(1,0)) = [7] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((1,2),(2,0)) : Four 4) ((2,2),(1,0)) = [7, 11] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col1_row_9 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(0,1)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(0,1)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(0,1)) : Four 4) ((3,3),(1,0)) + (u : ℂ)^2 * (scaledSmall u 1 (((2,2),(0,1)) : Four 4) ((2,2),(1,0)) - scaledSmall u 1 (((2,2),(0,1)) : Four 4) ((3,3),(1,0)))) = 0
    have h0 : activeTerms (appendixSite 1) (((2,2),(0,1)) : Four 4) ((0,0),(1,0)) = [6, 9] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((2,2),(0,1)) : Four 4) ((1,1),(1,0)) = [6, 8] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((2,2),(0,1)) : Four 4) ((3,3),(1,0)) = [6] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((2,2),(0,1)) : Four 4) ((2,2),(1,0)) = [1, 6] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col1_row_10 u
  · change (u : ℂ)^2 * (((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(1,0)) : Four 4) ((0,0),(1,0))) + ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(1,0)) : Four 4) ((1,1),(1,0)))) + (1 - (2 : ℂ)*(u : ℂ)^2) * ((1 - (2 : ℂ)*(u : ℂ)^2) * scaledSmall u 1 (((2,2),(1,0)) : Four 4) ((3,3),(1,0)) + (u : ℂ)^2 * (scaledSmall u 1 (((2,2),(1,0)) : Four 4) ((2,2),(1,0)) - scaledSmall u 1 (((2,2),(1,0)) : Four 4) ((3,3),(1,0)))) = 0
    have h0 : activeTerms (appendixSite 1) (((2,2),(1,0)) : Four 4) ((0,0),(1,0)) = [5, 10] := by decide +kernel
    have h1 : activeTerms (appendixSite 1) (((2,2),(1,0)) : Four 4) ((1,1),(1,0)) = [5, 7] := by decide +kernel
    have h2 : activeTerms (appendixSite 1) (((2,2),(1,0)) : Four 4) ((3,3),(1,0)) = [5] := by decide +kernel
    have h3 : activeTerms (appendixSite 1) (((2,2),(1,0)) : Four 4) ((2,2),(1,0)) = [0, 5] := by decide +kernel
    simpa only [scaledSmall_active, h0, h1, h2, h3] using rep1_col1_row_11 u
#print axioms constSmall_rep1_col1

end WernerStage12
