import CStarReduction
import Stage11AlgebraicEnvelope
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible

open Matrix Polynomial Set

namespace WernerStage12

noncomputable def cStar : ℝ := Classical.choose WernerStage11.isolated_scalar_maximum

theorem cStar_isolation : cStar ∈ Ioo (43772432606/10^11 : ℝ) (43772432607/10^11 : ℝ) :=
  (Classical.choose_spec WernerStage11.isolated_scalar_maximum).1

theorem cStar_polynomial_identity : 3*cStar^6 + 4*cStar^4 + 20*cStar^2 - 4 = 0 :=
  (Classical.choose_spec WernerStage11.isolated_scalar_maximum).2.1

theorem cStar_unique_nonnegative_root {x : ℝ} (hx : 0 ≤ x)
    (hroot : 3*x^6 + 4*x^4 + 20*x^2 - 4 = 0) : x = cStar :=
  (Classical.choose_spec WernerStage11.isolated_scalar_maximum).2.2.2.2 x hx hroot

theorem two_block_upper {t C W M H I : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hW : W = t*C)
    (hT : (!![1+M, I; I, 1+H] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
    (hR : (!![-M-C^2, C*W-I; C*W-I, -H-t-W^2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef) :
    |W| ≤ cStar := by
  have hc : 0 ≤ cStar := (by norm_num : (0 : ℝ) ≤ 43772432606/10^11).trans cStar_isolation.1.le
  have h := (WernerStage11.square_le_envelope_of_blocks hW hT hR).trans
    ((Classical.choose_spec WernerStage11.isolated_scalar_maximum).2.2.1 t ht)
  exact abs_le_of_sq_le_sq h hc

noncomputable def cStarPolynomial : ℚ[X] := C 3*X^6 + C 4*X^4 + C 20*X^2 - C 4

private noncomputable def monicIntegral : ℤ[X] := X^6 + C 12*X^4 + C 540*X^2 - C 972

theorem cStar_polynomial_irreducible : Irreducible cStarPolynomial := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm : IsMonicOfDegree monicIntegral 6 := by
    unfold monicIntegral
    rw [add_assoc, sub_eq_add_neg, add_assoc]
    refine (isMonicOfDegree_X_pow ℤ 6).add_right ?_
    have h4 := natDegree_mul_le (p := (C 12 : ℤ[X])) (q := X^4)
    have h2 := natDegree_mul_le (p := (C 540 : ℤ[X])) (q := X^2)
    simp only [natDegree_C, natDegree_X_pow, zero_add] at h4 h2
    have hsum := natDegree_add_le (C 540*X^2 : ℤ[X]) (-(C 972))
    have hf := natDegree_add_le (C 12*X^4 : ℤ[X]) (C 540*X^2 + -C 972)
    simp only [natDegree_neg, natDegree_C] at hsum
    have hinner : (C 540*X^2 + -C 972 : ℤ[X]).natDegree ≤ 2 := hsum.trans (max_le h2 (by decide))
    simpa only [add_assoc] using hf.trans_lt (max_lt (h4.trans_lt (by decide : 4 < 6)) (hinner.trans_lt (by decide : 2 < 6)))
  have hmod : monicIntegral.map (Int.castRingHom (ZMod 5)) = residuePolynomial := by
    simp only [monicIntegral, residuePolynomial, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat, C_ofNat]
    have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
    linear_combination (2*X^4 + 108*X^2 - 195)*h5
  have hi : Irreducible monicIntegral :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5))
      monicIntegral hm.monic (hmod.symm ▸ residue_polynomial_irreducible)
  have hq := (hm.monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi
  have hscale : monicIntegral.map (algebraMap ℤ ℚ) =
      (cStarPolynomial.comp (C (1/3 : ℚ) * X)) * C (243 : ℚ) := by
    symm
    simp only [monicIntegral, cStarPolynomial, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat,
      sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp, ofNat_comp]
    calc
      _ = C ((3:ℚ)*(1/3)^6*243)*X^6 + C ((4:ℚ)*(1/3)^4*243)*X^4 +
          C ((20:ℚ)*(1/3)^2*243)*X^2 - C ((4:ℚ)*243) := by
        simp only [Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow]
        ring
      _ = _ := by norm_num
  rw [hscale] at hq
  have hu : IsUnit (C (243 : ℚ)) := IsUnit.map C (isUnit_iff_ne_zero.2 (by norm_num))
  exact (Polynomial.irreducible_comp_iff.mp ((irreducible_mul_isUnit hu).mp hq)).1

#print axioms cStar_polynomial_identity
#print axioms cStar_unique_nonnegative_root
#print axioms two_block_upper
#print axioms cStar_polynomial_irreducible

end WernerStage12




