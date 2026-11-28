import CStar
import Mathlib.Algebra.Order.Star.Real

open Matrix Set

namespace WernerStage12

private theorem restored_two_by_two {M H I : ℝ}
    (h : (!![1+H,I,I+M; I,1+M,H+I; I+M,H+I,1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef) :
    (!![1+M,I; I,1+H] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  let g := 1+H+M+2*I
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1+H,I,I+M; I,1+M,H+I; I+M,H+I,1]
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![1+M,I; I,1+H]
  let D : Matrix (Fin 3) (Fin 2) ℝ := !![-1/3,1; -1/3,-1; 2/3,0]
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,-1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4*g/3,0]
  have hP : P.PosSemidef := h
  have hg : 0 ≤ g := by
    have h₁ := hP.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
    simp [P, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h₁
    dsimp [g]
    linarith
  have hQ : Q.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · change 0 ≤ 4*g/3
      positivity
    · exact le_rfl
  have he : Vᴴ*T*V = Dᴴ*P*D+Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V, T, D, P, Q, g, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  have hV : (Vᴴ*T*V).PosSemidef := he.symm ▸ (hP.conjTranspose_mul_mul_same D).add hQ
  let U : Matrix (Fin 2) (Fin 2) ℝ := (1/2 : ℝ) • V
  have hU : V*U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V,U,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have hcongr : Uᴴ*(Vᴴ*T*V)*U = T := by
    calc
      _ = (V*U)ᴴ*T*(V*U) := by rw [Matrix.conjTranspose_mul]; noncomm_ring
      _ = _ := by simp [hU]
  change T.PosSemidef
  exact hcongr ▸ hV.conjTranspose_mul_mul_same U

private theorem schur_two_by_two {t C W H I M : ℝ}
    (hS : (!![-M,-I,C; -I,-H-t,-W; C,-W,1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef) :
    (!![-M-C^2,C*W-I; C*W-I,-H-t-W^2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  let D : Matrix (Fin 3) (Fin 2) ℝ := !![1,0;0,1;-C,W]
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![-M,-I,C; -I,-H-t,-W; C,-W,1]
  have he : Dᴴ*S*D = !![-M-C^2,C*W-I; C*W-I,-H-t-W^2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D,S,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  exact he ▸ hS.conjTranspose_mul_mul_same D

/-- The two concrete limiting compressions imply the sharp scalar bound. -/
theorem upper_of_limiting_representatives {t C W M H I : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hW : W = t*C)
    (hP : (!![1+H,I,I+M; I,1+M,H+I; I+M,H+I,1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef)
    (hS : (!![-M,-I,C; -I,-H-t,-W; C,-W,1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef) :
    |W| ≤ cStar := two_block_upper ht hW (restored_two_by_two hP) (schur_two_by_two hS)

#print axioms upper_of_limiting_representatives

private theorem correction_psd {A B : ℝ}
    (h : (!![1-A,-B; -B,1-A] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef) :
    (!![1-A,-B,0; -B,1-A,0; 0,0,1-A-B] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  have hplus := h.dotProduct_mulVec_nonneg ![1,1]
  have hminus := h.dotProduct_mulVec_nonneg ![1,-1]
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hplus hminus
  have ha : 0 ≤ (1-A-B)/2 := by linarith
  have hb : 0 ≤ (1-A+B)/2 := by linarith
  have hc : 0 ≤ 1-A-B := by linarith
  let U : Matrix (Fin 3) (Fin 1) ℝ := !![1;1;0]
  let V : Matrix (Fin 3) (Fin 1) ℝ := !![1;-1;0]
  let Z : Matrix (Fin 3) (Fin 1) ℝ := !![0;0;1]
  have hU := (Matrix.posSemidef_self_mul_conjTranspose U).smul ha
  have hV := (Matrix.posSemidef_self_mul_conjTranspose V).smul hb
  have hZ := (Matrix.posSemidef_self_mul_conjTranspose Z).smul hc
  have he : ((1-A-B)/2) • (U*Uᴴ) + ((1-A+B)/2) • (V*Vᴴ) + (1-A-B) • (Z*Zᴴ) =
      !![1-A,-B,0; -B,1-A,0; 0,0,1-A-B] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U,V,Z,Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,Function.swap,Matrix.vecHead] <;> ring
  exact he ▸ (hU.add hV).add hZ

theorem upper_of_uncorrected_limiting_representatives {t C W A B M H I : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hW : W = t*C)
    (hP : (!![A+H,B+I,I+M; B+I,A+M,H+I; I+M,H+I,A+B] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef)
    (hS : (!![-M,-I,C; -I,-H-t,-W; C,-W,1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef)
    (hB : (!![1-A,-B; -B,1-A] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef) :
    |W| ≤ cStar := by
  apply upper_of_limiting_representatives ht hW _ hS
  have hp := hP.add (correction_psd hB)
  have he :
      (!![A+H,B+I,I+M; B+I,A+M,H+I; I+M,H+I,A+B] : Matrix (Fin 3) (Fin 3) ℝ) +
       !![1-A,-B,0; -B,1-A,0;0,0,1-A-B] = !![1+H,I,I+M; I,1+M,H+I; I+M,H+I,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.add_apply] <;> ring
  exact he ▸ hp

#print axioms upper_of_uncorrected_limiting_representatives
end WernerStage12




