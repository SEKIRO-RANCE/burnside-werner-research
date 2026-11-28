import CStarCompress

open Matrix Set

namespace WernerStage12

/-- The sharp scalar bound is attained in the two limiting representative matrices. -/
theorem cStar_attains_limiting_representatives :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ C M H I : ℝ, cStar = t*C ∧
      (!![1+H,I,I+M; I,1+M,H+I; I+M,H+I,1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef ∧
      (!![-M,-I,C; -I,-H-t,-cStar; C,-cStar,1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  have hw : 0 < cStar := (by norm_num : (0 : ℝ) < 43772432606/10^11).trans cStar_isolation.1
  obtain ⟨t, ht, hf⟩ := (Classical.choose_spec WernerStage11.isolated_scalar_maximum).2.2.2.1
  change t^2*(1-t)/(1-t+t^2) = cStar^2 at hf
  have hd : 0 < 1-t+t^2 := by nlinarith [sq_nonneg (t-1/2)]
  have ht0 : 0 < t := by
    by_contra! hn
    have ht' : t = 0 := le_antisymm hn ht.1
    simp [ht'] at hf
    exact (pow_ne_zero 2 hw.ne') hf.symm
  have ht1 : t < 1 := by
    by_contra! hn
    have ht' : t = 1 := le_antisymm ht.2 hn
    simp [ht'] at hf
    exact (pow_ne_zero 2 hw.ne') hf.symm
  let C := cStar/t
  have hC : 0 < C := div_pos hw ht0
  have hW : cStar = t*C := by dsimp [C]; field_simp
  have hlink := (div_eq_iff hd.ne').mp hf
  have hdet : (1-C^2)*(1-t) = cStar^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht0.ne')
    rw [hW] at hlink ⊢
    linear_combination hlink
  have a_pos : 0 < 1-C^2 := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr ht.2)
    rw [hdet] at hh
    nlinarith [sq_pos_of_pos hw]
  let a := 1-C^2
  let b := C*cStar
  let e := 1-t-cStar^2
  have ha : a ≠ 0 := a_pos.ne'
  have hb : 0 < b := mul_pos hC hw
  have hab : 0 < a+b := add_pos a_pos hb
  have hbe : b^2 = a*e := by dsimp [a,b,e]; linear_combination -hdet
  let p := a/(a+b)
  let q := b/(a+b)
  let scale := (a+b)^2/a
  have hpq : p+q = 1 := by dsimp [p,q]; rw [← add_div, div_self hab.ne']
  have hscale : scale = a+2*b+e := by
    dsimp [scale]
    apply (div_eq_iff a_pos.ne').2
    linear_combination hbe
  have hg : 1 ≤ scale := by
    rw [hscale]
    dsimp [a,b,e]
    calc
      1 ≤ 1+(1-t)*(1-(1-t)*C^2) := by
        have hh : (1-t)*C^2 ≤ 1 := by
          calc
            _ ≤ 1*C^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg C)
            _ ≤ 1 := by linarith
        linarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hh)]
      _ = _ := by rw [hW]; ring
  have hpp : scale*p^2 = a := by
    dsimp only [scale,p]
    field_simp [ha,hab.ne']
  have hpq' : scale*(p*q) = b := by
    dsimp only [scale,p,q]
    field_simp [ha,hab.ne']
  have hqq : scale*q^2 = e := by
    calc
      _ = b^2/a := by
        dsimp only [scale,q]
        field_simp [ha,hab.ne']
      _ = e := (div_eq_iff ha).2 (by simpa only [mul_comm e a] using hbe)
  dsimp only [a] at hpp
  dsimp only [b] at hpq'
  dsimp only [e] at hqq
  let P := vecMulVec ![q,p,(-1 : ℝ)] ![q,p,(-1 : ℝ)]
  let R := vecMulVec ![p,q,(0 : ℝ)] ![p,q,(0 : ℝ)]
  let S := vecMulVec ![C,-cStar,(1 : ℝ)] ![C,-cStar,(1 : ℝ)]
  have hgram (v : Fin 3 → ℝ) : (vecMulVec v v).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star v
  refine ⟨t, ⟨ht0,ht1⟩, C, p^2-1, q^2-1, p*q, hW, ?_, ?_⟩
  · have hP : P = !![1+(q^2-1),p*q,p*q+(p^2-1);
      p*q,1+(p^2-1),(q^2-1)+p*q; p*q+(p^2-1),(q^2-1)+p*q,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [P, vecMulVec_apply] <;> try ring
      · linear_combination -(p+1)*hpq
      · linear_combination -(q+1)*hpq
      · linear_combination -(p+1)*hpq
      · linear_combination -(q+1)*hpq
    exact hP ▸ hgram _
  · have hS : (scale-1) • R + S =
      !![-(p^2-1),-(p*q),C; -(p*q),-(q^2-1)-t,-cStar; C,-cStar,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [R,S,vecMulVec_apply]
      · linear_combination hpp
      · linear_combination hpq'
      · linear_combination hpq'
      · linear_combination hqq
    exact hS ▸ ((hgram _).smul (sub_nonneg.mpr hg)).add (hgram _)

#print axioms cStar_attains_limiting_representatives

end WernerStage12
