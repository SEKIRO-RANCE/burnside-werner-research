import NoGoReduction
import NoGoEntries

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private noncomputable def witnessWeight (n : ℕ) (x : ℝ) : Fin (n+2) → ℂ :=
  Fin.cons (x : ℂ) (Fin.cons (1-(x:ℂ)) (fun _ => 1/2))

private noncomputable def witnessVector (n : ℕ) (x : ℝ) : Pair (n+2) → ℂ :=
  fun i => witnessWeight n x i.1 * delta i.1 i.2

private def witnessTest (n : ℕ) : Pair (n+2) ⊕ Pair (n+2) → ℂ :=
  Sum.elim (fun p => delta p (1,0)) (fun p => delta p (0,1))

private theorem quad_four_entries {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C D : Square ι)
    (x y : ι) :
    star (Sum.elim (fun p => delta p x) (fun p => delta p y) : ι ⊕ ι → ℂ) ⬝ᵥ
      ((fromBlocks A B C D).mulVec (Sum.elim (fun p => delta p x) (fun p => delta p y))) =
      A x x + B x y + C y x + D y y := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    delta, apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem two_coordinate_quadratic (n : ℕ) (a t b c x : ℝ) :
    (star (witnessTest n) ⬝ᵥ ((omega (a:ℂ) (t:ℂ) (b:ℂ) (c:ℂ) (witnessVector n x)).mulVec
      (witnessTest n))).re =
      2 * ((a*b-t*b-t*c)*x^2 + (a*b+a*c)*(1-x)^2 + a*b*(n:ℝ)/4) := by
  let d := n+2
  let v := witnessVector n x
  let w := maximallyCorrelated d-v
  let C := choiAction (familyChoi d (a:ℂ) (t:ℂ) (b:ℂ) (c:ℂ))
  change (star (witnessTest n) ⬝ᵥ ((fromBlocks (C (outer w w)) (C (outer v w))
    (C (outer w v)) (C (outer v v))).mulVec (witnessTest n))).re = _
  unfold witnessTest
  rw [quad_four_entries]
  simp only [C, family_choi_entry, delta, if_pos rfl, show (0 : Fin d) ≠ 1 by
    intro h; have := congrArg Fin.val h; simp [d] at this, show (1 : Fin d) ≠ 0 by
    intro h; have := congrArg Fin.val h; simp [d] at this, ite_false, mul_zero, zero_mul, mul_one, one_mul,
    zero_add, add_zero, sub_zero, zero_sub]
  -- Both diagonal terms use the same squared norm.
  have hv (i j : Fin d) : v (i,j) = if i = j then witnessWeight n x i else 0 := by
    simp [v,witnessVector,delta,mul_ite]
  have hw (i j : Fin d) : w (i,j) = if i = j then 1-witnessWeight n x i else 0 := by
    by_cases h : i = j <;> simp [w,maximallyCorrelated,v,witnessVector,delta,h]
  have hnV : (outer v v).trace = (x:ℂ)^2 + (1-(x:ℂ))^2 + (n:ℂ)/4 := by
    simp only [Matrix.trace, Fintype.sum_prod_type, Matrix.diag_apply, outer, vecMulVec_apply,
      Pi.star_apply, hv, mul_ite, apply_ite star, star_zero, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [d, Fin.sum_univ_succ, witnessWeight, Complex.conj_ofReal, pow_two,
      Complex.star_def, mul_add, add_mul]
    norm_num [map_ofNat]
    ring
  have hnW : (outer w w).trace = (x:ℂ)^2 + (1-(x:ℂ))^2 + (n:ℂ)/4 := by
    simp only [Matrix.trace, Fintype.sum_prod_type, Matrix.diag_apply, outer, vecMulVec_apply,
      Pi.star_apply, hw, mul_ite, apply_ite star, star_zero, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [d, Fin.sum_univ_succ, witnessWeight, Complex.conj_ofReal, pow_two,
      Complex.star_def, mul_add, add_mul]
    norm_num [map_ofNat]
    ring
  rw [hnV, hnW]
  simp only [outer, vecMulVec_apply, Pi.star_apply]
  simp_rw [hv, hw]
  simp [d, witnessWeight, Complex.star_def, Complex.conj_ofReal, mul_ite, ite_mul]
  norm_num [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_re,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.normSq]
  ring

private theorem normalized_omega {d : ℕ} (a b ell beta : ℝ) (v : Pair d → ℂ) :
    omega (a:ℂ) ((a*ell:ℝ):ℂ) (b:ℂ) ((b*beta:ℝ):ℂ) v =
      (a*b:ℝ) • omega 1 (ell:ℂ) 1 (beta:ℂ) v := by
  have hj : familyChoi d (a:ℂ) ((a*ell:ℝ):ℂ) (b:ℂ) ((b*beta:ℝ):ℂ) =
      (a*b:ℝ) • familyChoi d (1:ℂ) (ell:ℂ) 1 (beta:ℂ) := by
    apply Matrix.ext
    intro p q
    change ((a:ℂ)*delta (p.1.1,p.2.1) (q.1.1,q.2.1) - ((a*ell:ℝ):ℂ)*
      delta (p.1.1,p.2.1) (q.2.1,q.1.1)) *
        ((b:ℂ)*delta (p.1.2,p.2.2) (q.1.2,q.2.2) +
          ((b*beta:ℝ):ℂ)*delta p.1.2 p.2.2*delta q.1.2 q.2.2) =
      ((a*b:ℝ):ℂ) *
        ((1*delta (p.1.1,p.2.1) (q.1.1,q.2.1) - (ell:ℂ)*delta (p.1.1,p.2.1) (q.2.1,q.1.1)) *
          (1*delta (p.1.2,p.2.2) (q.1.2,q.2.2) + (beta:ℂ)*delta p.1.2 p.2.2*delta q.1.2 q.2.2))
    push_cast
    ring
  have hc (J : Square (Four d)) (W : Square (Pair d)) :
      choiAction ((a*b:ℝ) • J) W = (a*b:ℝ) • choiAction J W := by
    apply Matrix.ext
    intro p q
    change (∑ i, ∑ j, (((a*b:ℝ):ℂ)*J (i,p) (j,q))*W i j) =
      ((a*b:ℝ):ℂ) * (∑ i, ∑ j, J (i,p) (j,q)*W i j)
    simp only [Finset.mul_sum,mul_assoc]
  simp only [omega,hj,hc]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> rfl

theorem scale_normalized_witness {d : ℕ} (a t b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∃ v : Pair d → ℂ, ∃ x : Pair d ⊕ Pair d → ℂ,
      (star x ⬝ᵥ ((omega 1 ((t/a:ℝ):ℂ) 1 ((c/b:ℝ):ℂ) v).mulVec x)).re < 0) :
    ∃ v : Pair d → ℂ, ∃ x : Pair d ⊕ Pair d → ℂ,
      (star x ⬝ᵥ ((omega (a:ℂ) (t:ℂ) (b:ℂ) (c:ℂ) v).mulVec x)).re < 0 := by
  obtain ⟨v,x,hx⟩ := h
  refine ⟨v,x,?_⟩
  have hs := normalized_omega a b (t/a) (c/b) v
  have ht : a*(t/a) = t := by field_simp
  have hcb : b*(c/b) = c := by field_simp
  rw [ht,hcb] at hs
  rw [hs, smul_mulVec, dotProduct_smul]
  change (((a*b:ℝ):ℂ) * (star x ⬝ᵥ
    ((omega 1 ((t/a:ℝ):ℂ) 1 ((c/b:ℝ):ℂ) v).mulVec x))).re < 0
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_neg_of_pos_of_neg (mul_pos ha hb) hx

theorem smaller_normalized_witness (d : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 6) (ell beta : ℝ)
    (hell : 1/(d:ℝ) < ell) (hle : ell ≤ 1) (hbeta : WernerStage7NoGo.boundary d ell < beta) :
    ∃ v : Pair d → ℂ, ∃ x : Pair d ⊕ Pair d → ℂ,
      (star x ⬝ᵥ ((omega 1 (ell:ℂ) 1 (beta:ℂ) v).mulVec x)).re < 0 := by
  have he : d = d-2+2 := by omega
  let n := d-2
  have he' : d = n+2 := he
  obtain ⟨x,hx⟩ := WernerStage7NoGo.two_coordinate_negative d hd hd' ell beta hell hle hbeta
  rw [he'] at hx ⊢
  refine ⟨witnessVector n x,witnessTest n,?_⟩
  have et := two_coordinate_quadratic n 1 ell 1 beta x
  norm_num at et
  rw [et]
  unfold WernerStage7NoGo.normalizedMargin at hx
  push_cast at hx
  nlinarith only [hx]

theorem zero_b_witness (d : ℕ) (hd : 2 ≤ d) (a t c : ℝ) (ht : 0 < t) (hc : 0 < c) :
    ∃ v : Pair d → ℂ, ∃ x : Pair d ⊕ Pair d → ℂ,
      (star x ⬝ᵥ ((omega (a:ℂ) (t:ℂ) 0 (c:ℂ) v).mulVec x)).re < 0 := by
  have he : d = d-2+2 := by omega
  let n := d-2
  have he' : d = n+2 := he
  rw [he']
  refine ⟨witnessVector n 1,witnessTest n,?_⟩
  have et := two_coordinate_quadratic n a t 0 c 1
  norm_num at et
  rw [et]
  nlinarith only [mul_pos ht hc]

theorem lower_no_go_of_seven
    (hseven : ∀ ell beta : ℝ, 1/7 < ell → ell ≤ 1 → WernerStage7NoGo.boundary 7 ell < beta →
      ∃ v : Pair 7 → ℂ, ∃ x : Pair 7 ⊕ Pair 7 → ℂ,
        (star x ⬝ᵥ ((omega 1 (ell:ℂ) 1 (beta:ℂ) v).mulVec x)).re < 0) :
    LowerDimensionalNoGo := by
  intro d hd hd' a t b c hL hb hM hnpt
  have hneg := npt_image_scalar d hd a t b c hL hb hM hnpt
  obtain ⟨ha,ht,hc,hell,hle,hbeta⟩ := no_go_normalized_parameters d hd a t b c hL hb hM hneg
  by_cases h0 : b = 0
  · subst b
    exact zero_b_witness d hd a t c ht hc
  · have hb' := lt_of_le_of_ne hb (Ne.symm h0)
    have hbeta' := hbeta.resolve_left h0
    apply scale_normalized_witness a t b c ha hb'
    by_cases h7 : d = 7
    · subst d; exact hseven (t/a) (c/b) hell hle hbeta'
    · exact smaller_normalized_witness d hd (by omega) (t/a) (c/b) hell hle hbeta'

end WernerStage7
