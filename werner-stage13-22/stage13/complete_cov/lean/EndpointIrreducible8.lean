import EndpointDegreeSeven

open Polynomial

namespace WernerStage13

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

private noncomputable def residue8 : (ZMod 17)[X] := X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))
private noncomputable def monic8 : ℤ[X] := X^7 + ((14016) * X^6 + (9830400) * X^5 + (7851737088) * X^4 + (6597069766656) * X^3 + (25332747903959040) * X^2 + (-2449958197289549824) * X^1 + (-2434970217729660813312))
private noncomputable def short8_0_2 : (ZMod 17)[X] := (1) * X^2

private theorem step8_0_2 : residue8 ∣ X^2 - short8_0_2 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ X*X-short8_0_2 := by
    refine ⟨(0), ?_⟩
    unfold residue8 short8_0_2
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * (0) + 17*(0) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short8_0_4 : (ZMod 17)[X] := (1) * X^4

private theorem step8_0_4 : residue8 ∣ X^4 - short8_0_4 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_0_2*short8_0_2-short8_0_4 := by
    refine ⟨(0), ?_⟩
    unfold residue8 short8_0_2 short8_0_4
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * (0) + 17*(0) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_0_2 step8_0_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def short8_0_8 : (ZMod 17)[X] := (-1) * X^6 + (1) * X^5 + (-2) * X^4 + (-8) * X^3 + (6) * X^2 + (-4) * X^1 + (-2)

private theorem step8_0_8 : residue8 ∣ X^8 - short8_0_8 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_0_4*short8_0_4-short8_0_8 := by
    refine ⟨((1) * X^1 + (-8)), ?_⟩
    unfold residue8 short8_0_4 short8_0_8
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((1) * X^1 + (-8)) + 17*((4) * X^6 + (-1) * X^5 + (-4) * X^4 + (3) * X^3 + (2) * X^2 + (2)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_0_4 step8_0_4) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+4=8 by decide] using hb
private noncomputable def short8_0_16 : (ZMod 17)[X] := (5) * X^6 + (2) * X^5 + (4) * X^4 + (-6) * X^3 + (6) * X^2 + (-5) * X^1 + (5)

private theorem step8_0_16 : residue8 ∣ X^16 - short8_0_16 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_0_8*short8_0_8-short8_0_16 := by
    refine ⟨((1) * X^5 + (7) * X^4 + (3) * X^3 + (1) * X^1 + (4)), ?_⟩
    unfold residue8 short8_0_8 short8_0_16
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((1) * X^5 + (7) * X^4 + (3) * X^3 + (1) * X^1 + (4)) + 17*((-1) * X^11 + (-3) * X^10 + (1) * X^9 + (2) * X^8 + (1) * X^7 + (-3) * X^6 + (-5) * X^5 + (6) * X^4 + (-3) * X^3 + (-2) * X^2 + (1) * X^1 + (-1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_0_8 step8_0_8) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 8+8=16 by decide] using hb
private noncomputable def iterate8_1 : (ZMod 17)[X] := (-4) * X^6 + (2) * X^5 + (-7) * X^3 + (4) * X^2 + (5) * X^1 + (-3)

private theorem step8_0 : residue8 ∣ X^17 - iterate8_1 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_0_16*X-iterate8_1 := by
    refine ⟨((5)), ?_⟩
    unfold residue8 short8_0_16 iterate8_1
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((5)) + 17*((-2) * X^6 + (1) * X^5 + (2) * X^4 + (-1) * X^3 + (-2) * X^2 + (-1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_0_16 (show residue8 ∣ X^1-X by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 16+1=17 by decide] using hb
private noncomputable def short8_1_2 : (ZMod 17)[X] := (7) * X^6 + (7) * X^5 + (-3) * X^4 + (7) * X^3 + (-7) * X^2 + (8) * X^1 + (-7)

private theorem step8_1_2 : residue8 ∣ iterate8_1^2 - short8_1_2 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ iterate8_1*iterate8_1-short8_1_2 := by
    refine ⟨((-1) * X^5 + (-8) * X^4 + (-3) * X^3 + (-3) * X^2 + (-1) * X^1 + (4)), ?_⟩
    unfold residue8 iterate8_1 short8_1_2
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-1) * X^5 + (-8) * X^4 + (-3) * X^3 + (-3) * X^2 + (-1) * X^1 + (4)) + 17*((1) * X^12 + (4) * X^10 + (3) * X^9 + (-6) * X^8 + (5) * X^6 + (-2) * X^5 + (2) * X^4 + (4) * X^3 + (-2) * X^1) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short8_1_4 : (ZMod 17)[X] := (-6) * X^6 + (5) * X^5 + (1) * X^4 + (3) * X^3 + (7) * X^2 + (-7) * X^1 + (6)

private theorem step8_1_4 : residue8 ∣ iterate8_1^4 - short8_1_4 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_1_2*short8_1_2-short8_1_4 := by
    refine ⟨((-2) * X^5 + (-5) * X^4 + (7) * X^3 + (3) * X^2 + (-5) * X^1 + (-2)), ?_⟩
    unfold residue8 short8_1_2 short8_1_4
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-2) * X^5 + (-5) * X^4 + (7) * X^3 + (3) * X^2 + (-5) * X^1 + (-2)) + 17*((3) * X^12 + (7) * X^11 + (2) * X^10 + (-2) * X^9 + (-1) * X^8 + (7) * X^7 + (7) * X^6 + (-20) * X^5 + (13) * X^4 + (-12) * X^3 + (9) * X^2 + (-5) * X^1 + (3)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_1_2 step8_1_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def short8_1_8 : (ZMod 17)[X] := (-3) * X^6 + (-4) * X^5 + (8) * X^4 + (7) * X^3 + (-7) * X^2 + (-1) * X^1 + (-1)

private theorem step8_1_8 : residue8 ∣ iterate8_1^8 - short8_1_8 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_1_4*short8_1_4-short8_1_8 := by
    refine ⟨((2) * X^5 + (-8) * X^4 + (-2) * X^3 + (-1) * X^2 + (-8) * X^1 + (5)), ?_⟩
    unfold residue8 short8_1_4 short8_1_8
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((2) * X^5 + (-8) * X^4 + (-2) * X^3 + (-1) * X^2 + (-8) * X^1 + (5)) + 17*((2) * X^12 + (-4) * X^11 + (5) * X^10 + (-1) * X^9 + (-7) * X^8 + (14) * X^7 + (-8) * X^6 + (3) * X^5 + (8) * X^4 + (-3) * X^3 + (7) * X^2 + (-3) * X^1 + (1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_1_4 step8_1_4) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+4=8 by decide] using hb
private noncomputable def short8_1_16 : (ZMod 17)[X] := (-1) * X^6 + (-8) * X^4 + (3) * X^3 + (-8) * X^1 + (2)

private theorem step8_1_16 : residue8 ∣ iterate8_1^16 - short8_1_16 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_1_8*short8_1_8-short8_1_16 := by
    refine ⟨((-8) * X^5 + (3) * X^4 + (5) * X^3 + (3) * X^2 + (-6) * X^1 + (4)), ?_⟩
    unfold residue8 short8_1_8 short8_1_16
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-8) * X^5 + (3) * X^4 + (5) * X^3 + (3) * X^2 + (-6) * X^1 + (4)) + 17*((1) * X^12 + (5) * X^11 + (-5) * X^10 + (-12) * X^9 + (7) * X^8 + (17) * X^7 + (-7) * X^6 + (-9) * X^5 + (4) * X^4 + (-1) * X^3 + (-1) * X^2 + (2) * X^1 + (-1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_1_8 step8_1_8) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 8+8=16 by decide] using hb
private noncomputable def iterate8_2 : (ZMod 17)[X] := (-3) * X^6 + (-5) * X^5 + (-2) * X^4 + (8) * X^3 + (-3) * X^2 + (4) * X^1 + (-3)

private theorem step8_1 : residue8 ∣ iterate8_1^17 - iterate8_2 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_1_16*iterate8_1-iterate8_2 := by
    refine ⟨((4) * X^5 + (-7) * X^3 + (-1) * X^2 + (-1) * X^1 + (-5)), ?_⟩
    unfold residue8 short8_1_16 iterate8_1 iterate8_2
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((4) * X^5 + (-7) * X^3 + (-1) * X^2 + (-1) * X^1 + (-5)) + 17*((-2) * X^11 + (3) * X^10 + (4) * X^9 + (-2) * X^8 + (1) * X^7 + (-1) * X^5 + (4) * X^4 + (2) * X^1 + (1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_1_16 (show residue8 ∣ iterate8_1^1-iterate8_1 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 16+1=17 by decide] using hb
private noncomputable def short8_2_2 : (ZMod 17)[X] := (-8) * X^6 + (7) * X^5 + (7) * X^4 + (-4) * X^3 + (-1) * X^2 + (-4) * X^1 + (5)

private theorem step8_2_2 : residue8 ∣ iterate8_2^2 - short8_2_2 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ iterate8_2*iterate8_2-short8_2_2 := by
    refine ⟨((-8) * X^5 + (-8) * X^4 + (-8) * X^3 + (-1) * X^2 + (-5) * X^1 + (1)), ?_⟩
    unfold residue8 iterate8_2 short8_2_2
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-8) * X^5 + (-8) * X^4 + (-8) * X^3 + (-1) * X^2 + (-5) * X^1 + (1)) + 17*((1) * X^12 + (6) * X^11 + (5) * X^10 + (-3) * X^9 + (-5) * X^8 + (2) * X^7 + (7) * X^6 + (9) * X^4 + (-1) * X^3 + (2) * X^2) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short8_2_4 : (ZMod 17)[X] := (-8) * X^6 + (-6) * X^5 + (1) * X^4 + (5) * X^3 + (5) * X^2 + (6) * X^1 + (5)

private theorem step8_2_4 : residue8 ∣ iterate8_2^4 - short8_2_4 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_2_2*short8_2_2-short8_2_4 := by
    refine ⟨((-4) * X^5 + (5) * X^4 + (4) * X^3 + (-6) * X^2 + (-3) * X^1 + (5)), ?_⟩
    unfold residue8 short8_2_2 short8_2_4
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-4) * X^5 + (5) * X^4 + (4) * X^3 + (-6) * X^2 + (-3) * X^1 + (5)) + 17*((4) * X^12 + (-5) * X^11 + (-7) * X^10 + (7) * X^9 + (8) * X^8 + (1) * X^7 + (-16) * X^6 + (3) * X^5 + (10) * X^4 + (-4) * X^3 + (-2) * X^1) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_2_2 step8_2_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def short8_2_8 : (ZMod 17)[X] := (4) * X^6 + (-2) * X^5 + (-2) * X^4 + (5) * X^3 + (1) * X^2 + (-7)

private theorem step8_2_8 : residue8 ∣ iterate8_2^8 - short8_2_8 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_2_4*short8_2_4-short8_2_8 := by
    refine ⟨((-4) * X^5 + (-8) * X^4 + (4) * X^3 + (7) * X^2 + (-2) * X^1 + (8)), ?_⟩
    unfold residue8 short8_2_4 short8_2_8
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-4) * X^5 + (-8) * X^4 + (4) * X^3 + (7) * X^2 + (-2) * X^1 + (8)) + 17*((4) * X^12 + (8) * X^11 + (4) * X^10 + (-11) * X^9 + (-13) * X^8 + (-1) * X^7 + (-7) * X^6 + (-2) * X^5 + (10) * X^4 + (3) * X^3 + (1) * X^2 + (4) * X^1) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_2_4 step8_2_4) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+4=8 by decide] using hb
private noncomputable def short8_2_16 : (ZMod 17)[X] := (1) * X^6 + (-5) * X^5 + (1) * X^4 + (4) * X^3 + (-3) * X^2 + (3) * X^1 + (-3)

private theorem step8_2_16 : residue8 ∣ iterate8_2^16 - short8_2_16 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_2_8*short8_2_8-short8_2_16 := by
    refine ⟨((-1) * X^5 + (-8) * X^4 + (-2) * X^3 + (-2) * X^2 + (-5) * X^1 + (-4)), ?_⟩
    unfold residue8 short8_2_8 short8_2_16
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-1) * X^5 + (-8) * X^4 + (-2) * X^3 + (-2) * X^2 + (-5) * X^1 + (-4)) + 17*((1) * X^12 + (3) * X^10 + (2) * X^9 + (-3) * X^8 + (3) * X^7 + (1) * X^6 + (1) * X^5 + (4) * X^4 + (-1) * X^3 + (1) * X^2 + (1) * X^1 + (4)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_2_8 step8_2_8) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 8+8=16 by decide] using hb
private noncomputable def iterate8_3 : (ZMod 17)[X] := (-4) * X^6 + (-1) * X^5 + (6) * X^4 + (-2) * X^3 + (-3) * X^2 + (-2)

private theorem step8_2 : residue8 ∣ iterate8_2^17 - iterate8_3 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_2_16*iterate8_2-iterate8_3 := by
    refine ⟨((-3) * X^5 + (-6) * X^3 + (8) * X^2 + (-1) * X^1 + (7)), ?_⟩
    unfold residue8 short8_2_16 iterate8_2 iterate8_3
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-3) * X^5 + (-6) * X^3 + (8) * X^2 + (-1) * X^1 + (7)) + 17*((2) * X^11 + (1) * X^10 + (1) * X^9 + (-7) * X^8 + (1) * X^7 + (3) * X^6 + (4) * X^4 + (-4) * X^3 + (-2) * X^2 + (-1) * X^1 + (-1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_2_16 (show residue8 ∣ iterate8_2^1-iterate8_2 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 16+1=17 by decide] using hb
private noncomputable def short8_3_2 : (ZMod 17)[X] := (-8) * X^6 + (8) * X^5 + (-3) * X^4 + (-4) * X^3 + (6) * X^2 + (6) * X^1 + (-2)

private theorem step8_3_2 : residue8 ∣ iterate8_3^2 - short8_3_2 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ iterate8_3*iterate8_3-short8_3_2 := by
    refine ⟨((-1) * X^5 + (-1) * X^4 + (-8) * X^3 + (6) * X^2 + (7) * X^1 + (-7)), ?_⟩
    unfold residue8 iterate8_3 short8_3_2
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-1) * X^5 + (-1) * X^4 + (-8) * X^3 + (6) * X^2 + (7) * X^1 + (-7)) + 17*((1) * X^12 + (1) * X^11 + (-2) * X^10 + (3) * X^9 + (-1) * X^8 + (-6) * X^7 + (10) * X^6 + (3) * X^5 + (-8) * X^4 + (3) * X^3 + (1) * X^2 + (-2) * X^1 + (2)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short8_3_4 : (ZMod 17)[X] := (-1) * X^5 + (-5) * X^4 + (-3) * X^3 + (-3) * X^2 + (3) * X^1

private theorem step8_3_4 : residue8 ∣ iterate8_3^4 - short8_3_4 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_3_2*short8_3_2-short8_3_4 := by
    refine ⟨((-4) * X^5 + (6) * X^4 + (1) * X^3 + (-6) * X^2 + (6) * X^1 + (1)), ?_⟩
    unfold residue8 short8_3_2 short8_3_4
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-4) * X^5 + (6) * X^4 + (1) * X^3 + (-6) * X^2 + (6) * X^1 + (1)) + 17*((4) * X^12 + (-6) * X^11 + (3) * X^10 + (-2) * X^8 + (-3) * X^7 + (2) * X^6 + (-1) * X^5 + (-1) * X^4 + (3) * X^3 + (2) * X^2 + (-3) * X^1) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_3_2 step8_3_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def short8_3_8 : (ZMod 17)[X] := (-1) * X^6 + (3) * X^5 + (5) * X^4 + (-7) * X^3 + (-5) * X^2 + (-4) * X^1 + (2)

private theorem step8_3_8 : residue8 ∣ iterate8_3^8 - short8_3_8 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_3_4*short8_3_4-short8_3_8 := by
    refine ⟨((1) * X^3 + (2) * X^2 + (1) * X^1 + (8)), ?_⟩
    unfold residue8 short8_3_4 short8_3_8
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((1) * X^3 + (2) * X^2 + (1) * X^1 + (8)) + 17*((1) * X^8 + (2) * X^7 + (-1) * X^6 + (2) * X^4 + (-4) * X^3 + (-2) * X^2 + (-2)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_3_4 step8_3_4) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+4=8 by decide] using hb
private noncomputable def short8_3_16 : (ZMod 17)[X] := (-3) * X^6 + (7) * X^5 + (-5) * X^4 + (-4) * X^3 + (-2) * X^2 + (2) * X^1 + (-1)

private theorem step8_3_16 : residue8 ∣ iterate8_3^16 - short8_3_16 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_3_8*short8_3_8-short8_3_16 := by
    refine ⟨((1) * X^5 + (3) * X^4 + (-5) * X^3 + (-1) * X^2 + (4) * X^1 + (-3)), ?_⟩
    unfold residue8 short8_3_8 short8_3_16
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((1) * X^5 + (3) * X^4 + (-5) * X^3 + (-1) * X^2 + (4) * X^1 + (-3)) + 17*((-1) * X^11 + (-1) * X^10 + (6) * X^9 + (-11) * X^7 + (1) * X^6 + (5) * X^5 + (3) * X^4 + (2) * X^3 + (1) * X^2 + (-2) * X^1 + (1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_3_8 step8_3_8) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 8+8=16 by decide] using hb
private noncomputable def iterate8_4 : (ZMod 17)[X] := (7) * X^6 + (8) * X^5 + (-7) * X^4 + (-7) * X^3 + (-3) * X^2 + (4) * X^1

private theorem step8_3 : residue8 ∣ iterate8_3^17 - iterate8_4 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_3_16*iterate8_3-iterate8_4 := by
    refine ⟨((-5) * X^5 + (-2) * X^4 + (-4) * X^3 + (4) * X^2 + (-2) * X^1 + (-8)), ?_⟩
    unfold residue8 short8_3_16 iterate8_3 iterate8_4
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-5) * X^5 + (-2) * X^4 + (-4) * X^3 + (4) * X^2 + (-2) * X^1 + (-8)) + 17*((1) * X^12 + (1) * X^11 + (3) * X^9 + (-3) * X^8 + (8) * X^6 + (-1) * X^5 + (-3) * X^4 + (5) * X^3 + (2) * X^2 + (2)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_3_16 (show residue8 ∣ iterate8_3^1-iterate8_3 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 16+1=17 by decide] using hb
private noncomputable def short8_4_2 : (ZMod 17)[X] := (8) * X^6 + (7) * X^5 + (-6) * X^4 + (5) * X^3 + (4) * X^2 + (4)

private theorem step8_4_2 : residue8 ∣ iterate8_4^2 - short8_4_2 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ iterate8_4*iterate8_4-short8_4_2 := by
    refine ⟨((-2) * X^5 + (-8) * X^4 + (7) * X^3 + (-1)), ?_⟩
    unfold residue8 iterate8_4 short8_4_2
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-2) * X^5 + (-8) * X^4 + (7) * X^3 + (-1)) + 17*((3) * X^12 + (8) * X^11 + (1) * X^10 + (-18) * X^9 + (-8) * X^8 + (13) * X^7 + (9) * X^6 + (-3) * X^5 + (-1) * X^4 + (-3) * X^3 + (1) * X^2) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short8_4_4 : (ZMod 17)[X] := (-5) * X^6 + (1) * X^5 + (6) * X^4 + (4) * X^3 + (-5) * X^2 + (-4) * X^1 + (-4)

private theorem step8_4_4 : residue8 ∣ iterate8_4^4 - short8_4_4 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_4_2*short8_4_2-short8_4_4 := by
    refine ⟨((-4) * X^5 + (8) * X^4 + (-4) * X^3 + (3) * X^2 + (1) * X^1 + (5)), ?_⟩
    unfold residue8 short8_4_2 short8_4_4
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-4) * X^5 + (8) * X^4 + (-4) * X^3 + (3) * X^2 + (1) * X^1 + (5)) + 17*((4) * X^12 + (8) * X^11 + (-7) * X^10 + (1) * X^9 + (13) * X^8 + (-4) * X^7 + (1) * X^6 + (8) * X^5 + (-3) * X^4 + (1) * X^3) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_4_2 step8_4_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def short8_4_8 : (ZMod 17)[X] := (-8) * X^5 + (-8) * X^4 + (8) * X^3 + (-1) * X^2 + (5) * X^1 + (8)

private theorem step8_4_8 : residue8 ∣ iterate8_4^8 - short8_4_8 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_4_4*short8_4_4-short8_4_8 := by
    refine ⟨((8) * X^5 + (-6) * X^4 + (-4) * X^3 + (-1) * X^2 + (-6) * X^1 + (2)), ?_⟩
    unfold residue8 short8_4_4 short8_4_8
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((8) * X^5 + (-6) * X^4 + (-4) * X^3 + (-1) * X^2 + (-6) * X^1 + (2)) + 17*((1) * X^12 + (-4) * X^11 + (1) * X^10 + (3) * X^9 + (5) * X^7 + (-8) * X^5 + (2) * X^4 + (2) * X^3 + (3) * X^2 + (3) * X^1) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_4_4 step8_4_4) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+4=8 by decide] using hb
private noncomputable def short8_4_16 : (ZMod 17)[X] := (6) * X^6 + (1) * X^5 + (-3) * X^4 + (7) * X^3 + (8) * X^2 + (-4) * X^1 + (4)

private theorem step8_4_16 : residue8 ∣ iterate8_4^16 - short8_4_16 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_4_8*short8_4_8-short8_4_16 := by
    refine ⟨((-4) * X^3 + (7) * X^2 + (4) * X^1 + (-2)), ?_⟩
    unfold residue8 short8_4_8 short8_4_16
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-4) * X^3 + (7) * X^2 + (4) * X^1 + (-2)) + 17*((4) * X^10 + (9) * X^9 + (-8) * X^8 + (-9) * X^7 + (6) * X^6 + (-13) * X^5 + (-7) * X^4 + (7) * X^3 + (-1) * X^2 + (4) * X^1 + (4)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_4_8 step8_4_8) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 8+8=16 by decide] using hb
private noncomputable def iterate8_5 : (ZMod 17)[X] := (-6) * X^6 + (6) * X^4 + (-4) * X^3 + (-2) * X^2 + (-2) * X^1 + (-8)

private theorem step8_4 : residue8 ∣ iterate8_4^17 - iterate8_5 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_4_16*iterate8_4-iterate8_5 := by
    refine ⟨((8) * X^5 + (8) * X^4 + (7) * X^3 + (8) * X^2 + (-4) * X^1 + (2)), ?_⟩
    unfold residue8 short8_4_16 iterate8_4 iterate8_5
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((8) * X^5 + (8) * X^4 + (7) * X^3 + (8) * X^2 + (-4) * X^1 + (2)) + 17*((2) * X^12 + (-1) * X^11 + (-6) * X^10 + (5) * X^8 + (3) * X^7 + (-8) * X^6 + (-10) * X^5 + (-2) * X^4 + (-4) * X^2 + (2) * X^1) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_4_16 (show residue8 ∣ iterate8_4^1-iterate8_4 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 16+1=17 by decide] using hb
private noncomputable def short8_5_2 : (ZMod 17)[X] := (1) * X^6 + (-5) * X^5 + (3) * X^4 + (3) * X^2 + (7) * X^1 + (1)

private theorem step8_5_2 : residue8 ∣ iterate8_5^2 - short8_5_2 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ iterate8_5*iterate8_5-short8_5_2 := by
    refine ⟨((2) * X^5 + (1) * X^4 + (-6) * X^3 + (-4) * X^2 + (2) * X^1 + (3)), ?_⟩
    unfold residue8 iterate8_5 short8_5_2
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((2) * X^5 + (1) * X^4 + (-6) * X^3 + (-4) * X^2 + (2) * X^1 + (3)) + 17*((2) * X^12 + (-1) * X^11 + (-4) * X^10 + (7) * X^9 + (4) * X^8 + (-7) * X^7 + (4) * X^6 + (4) * X^5 + (-3) * X^4 + (4) * X^3 + (2) * X^2 + (1) * X^1 + (3)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short8_5_4 : (ZMod 17)[X] := (-2) * X^6 + (-7) * X^5 + (-5) * X^3 + (7) * X^2 + (7) * X^1 + (-6)

private theorem step8_5_4 : residue8 ∣ iterate8_5^4 - short8_5_4 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_5_2*short8_5_2-short8_5_4 := by
    refine ⟨((1) * X^5 + (-1) * X^4 + (8) * X^3 + (-4) * X^2 + (6) * X^1 + (6)), ?_⟩
    unfold residue8 short8_5_2 short8_5_4
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((1) * X^5 + (-1) * X^4 + (8) * X^3 + (-4) * X^2 + (6) * X^1 + (6)) + 17*((-1) * X^11 + (2) * X^10 + (-5) * X^9 + (3) * X^8 + (-1) * X^7 + (-9) * X^6 + (5) * X^5 + (3) * X^4 + (-3) * X^3 + (2) * X^2 + (-1) * X^1 + (-1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_5_2 step8_5_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def short8_5_8 : (ZMod 17)[X] := (8) * X^6 + (-1) * X^5 + (-3) * X^4 + (4) * X^3 + (2) * X^2 + (-8) * X^1 + (-1)

private theorem step8_5_8 : residue8 ∣ iterate8_5^8 - short8_5_8 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_5_4*short8_5_4-short8_5_8 := by
    refine ⟨((4) * X^5 + (-4) * X^4 + (8) * X^3 + (-7) * X^2 + (-2) * X^1 + (5)), ?_⟩
    unfold residue8 short8_5_4 short8_5_8
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((4) * X^5 + (-4) * X^4 + (8) * X^3 + (-7) * X^2 + (-2) * X^1 + (5)) + 17*((5) * X^10 + (-1) * X^9 + (4) * X^8 + (-4) * X^7 + (-11) * X^6 + (5) * X^4 + (6) * X^3 + (-2) * X^2 + (-4) * X^1 + (1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_5_4 step8_5_4) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+4=8 by decide] using hb
private noncomputable def short8_5_16 : (ZMod 17)[X] := (6) * X^6 + (8) * X^5 + (3) * X^4 + (3) * X^3 + (2) * X^2 + (5) * X^1 + (2)

private theorem step8_5_16 : residue8 ∣ iterate8_5^16 - short8_5_16 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_5_8*short8_5_8-short8_5_16 := by
    refine ⟨((-4) * X^5 + (-1) * X^4 + (1) * X^2 + (7) * X^1 + (4)), ?_⟩
    unfold residue8 short8_5_8 short8_5_16
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-4) * X^5 + (-1) * X^4 + (1) * X^2 + (7) * X^1 + (4)) + 17*((4) * X^12 + (1) * X^11 + (-3) * X^10 + (2) * X^9 + (2) * X^8 + (-11) * X^7 + (8) * X^5 + (-4) * X^4 + (-6) * X^3 + (2) * X^2 + (-1) * X^1 + (-1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_5_8 step8_5_8) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 8+8=16 by decide] using hb
private noncomputable def iterate8_6 : (ZMod 17)[X] := (-7) * X^6 + (-4) * X^5 + (-3) * X^4 + (-5) * X^3 + (7) * X^2 + (5) * X^1 + (8)

private theorem step8_5 : residue8 ∣ iterate8_5^17 - iterate8_6 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_5_16*iterate8_5-iterate8_6 := by
    refine ⟨((-2) * X^5 + (2) * X^4 + (-4) * X^3 + (-6) * X^2 + (-8) * X^1 + (-6)), ?_⟩
    unfold residue8 short8_5_16 iterate8_5 iterate8_6
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-2) * X^5 + (2) * X^4 + (-4) * X^3 + (-6) * X^2 + (-8) * X^1 + (-6)) + 17*((-2) * X^12 + (-2) * X^11 + (2) * X^9 + (2) * X^8 + (-2) * X^7 + (-5) * X^6 + (-4) * X^5 + (-1) * X^4 + (3) * X^3 + (1) * X^2 + (-1) * X^1) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_5_16 (show residue8 ∣ iterate8_5^1-iterate8_5 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 16+1=17 by decide] using hb
private noncomputable def short8_6_2 : (ZMod 17)[X] := (-7) * X^5 + (2) * X^4 + (-4) * X^3 + (-6) * X^2 + (1)

private theorem step8_6_2 : residue8 ∣ iterate8_6^2 - short8_6_2 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ iterate8_6*iterate8_6-short8_6_2 := by
    refine ⟨((-2) * X^5 + (4) * X^4 + (3) * X^3 + (-2) * X^2 + (3) * X^1 + (3)), ?_⟩
    unfold residue8 iterate8_6 short8_6_2
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-2) * X^5 + (4) * X^4 + (3) * X^3 + (-2) * X^2 + (3) * X^1 + (3)) + 17*((3) * X^12 + (4) * X^11 + (1) * X^10 + (4) * X^9 + (1) * X^8 + (-7) * X^7 + (-14) * X^6 + (-7) * X^5 + (-3) * X^4 + (-3) * X^3 + (8) * X^2 + (4) * X^1 + (3)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short8_6_4 : (ZMod 17)[X] := (4) * X^6 + (8) * X^5 + (-4) * X^4 + (-4) * X^3 + (6) * X^2 + (-5) * X^1 + (-6)

private theorem step8_6_4 : residue8 ∣ iterate8_6^4 - short8_6_4 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_6_2*short8_6_2-short8_6_4 := by
    refine ⟨((-2) * X^3 + (5) * X^2 + (-3) * X^1 + (6)), ?_⟩
    unfold residue8 short8_6_2 short8_6_4
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-2) * X^3 + (5) * X^2 + (-3) * X^1 + (6)) + 17*((3) * X^10 + (-1) * X^9 + (1) * X^8 + (5) * X^7 + (-1) * X^6 + (5) * X^4 + (-1) * X^3 + (-4) * X^2 + (1) * X^1 + (-1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_6_2 step8_6_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def short8_6_8 : (ZMod 17)[X] := (-7) * X^6 + (-6) * X^5 + (2) * X^4 + (8) * X^3 + (4) * X^2 + (-5) * X^1 + (2)

private theorem step8_6_8 : residue8 ∣ iterate8_6^8 - short8_6_8 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_6_4*short8_6_4-short8_6_8 := by
    refine ⟨((-1) * X^5 + (4) * X^4 + (-3) * X^3 + (-5) * X^1), ?_⟩
    unfold residue8 short8_6_4 short8_6_8
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-1) * X^5 + (4) * X^4 + (-3) * X^3 + (-5) * X^1) + 17*((1) * X^12 + (4) * X^11 + (-4) * X^9 + (2) * X^8 + (5) * X^7 + (-10) * X^6 + (-7) * X^5 + (8) * X^4 + (1) * X^3 + (-3) * X^2 + (5) * X^1 + (2)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_6_4 step8_6_4) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+4=8 by decide] using hb
private noncomputable def short8_6_16 : (ZMod 17)[X] := (3) * X^6 + (4) * X^5 + (8) * X^4 + (-7) * X^3 + (6) * X^2 + (7) * X^1 + (-1)

private theorem step8_6_16 : residue8 ∣ iterate8_6^16 - short8_6_16 := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_6_8*short8_6_8-short8_6_16 := by
    refine ⟨((-2) * X^5 + (-2) * X^4 + (1) * X^3 + (4) * X^2 + (6) * X^1 + (-3)), ?_⟩
    unfold residue8 short8_6_8 short8_6_16
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-2) * X^5 + (-2) * X^4 + (1) * X^3 + (4) * X^2 + (6) * X^1 + (-3)) + 17*((3) * X^12 + (6) * X^11 + (1) * X^10 + (-10) * X^9 + (-11) * X^8 + (3) * X^7 + (11) * X^6 + (2) * X^5 + (-8) * X^4 + (-1) * X^3 + (2) * X^2 + (-3) * X^1 + (1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_6_8 step8_6_8) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 8+8=16 by decide] using hb

private theorem step8_6 : residue8 ∣ iterate8_6^17 - X := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue8 ∣ short8_6_16*iterate8_6-X := by
    refine ⟨((-4) * X^5 + (-8) * X^4 + (5) * X^3 + (-4) * X^2 + (4) * X^1 + (-2)), ?_⟩
    unfold residue8 short8_6_16 iterate8_6
    calc
      _ = (X^7 + ((8) * X^6 + (-3) * X^5 + (-8) * X^4 + (6) * X^3 + (5) * X^2 + (4))) * ((-4) * X^5 + (-8) * X^4 + (5) * X^3 + (-4) * X^2 + (4) * X^1 + (-2)) + 17*((-1) * X^12 + (-2) * X^10 + (-6) * X^9 + (-2) * X^8 + (1) * X^7 + (6) * X^6 + (1) * X^5 + (3) * X^4 + (6) * X^2 + (2) * X^1) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step8_6_16 (show residue8 ∣ iterate8_6^1-iterate8_6 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 16+1=17 by decide] using hb

private theorem coprime8 : IsCoprime residue8 (X^17-X) := by
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  obtain ⟨q,hq⟩ := step8_0
  have hB : ((-6) * X^5 + (6) * X^4 + (4) * X^3 + (7) * X^2 + (7) * X^1 + (-4))*residue8 + ((7) * X^6 + (-7) * X^5 + (-3) * X^4 + (-5) * X^3 + (-2) * X^1)*(iterate8_1-X) = 1 := by
    calc
      _ = (1 : (ZMod 17)[X]) + 17*((-2) * X^12 + (4) * X^10 + (2) * X^9 + (2) * X^8 + (2) * X^7 + (-5) * X^6 + (-1) * X^5 + (8) * X^4 + (2) * X^3 + (2) * X^1 + (-1)) := by
        unfold residue8 iterate8_1
        ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  refine ⟨((-6) * X^5 + (6) * X^4 + (4) * X^3 + (7) * X^2 + (7) * X^1 + (-4)) - ((7) * X^6 + (-7) * X^5 + (-3) * X^4 + (-5) * X^3 + (-2) * X^1)*q, ((7) * X^6 + (-7) * X^5 + (-3) * X^4 + (-5) * X^3 + (-2) * X^1), ?_⟩
  linear_combination hB + ((7) * X^6 + (-7) * X^5 + (-3) * X^4 + (-5) * X^3 + (-2) * X^1)*hq

private theorem degree_residue8 : IsMonicOfDegree residue8 7 := by
  unfold residue8
  apply (isMonicOfDegree_X_pow _ 7).add_right
  compute_degree!

private theorem degree_monic8 : IsMonicOfDegree monic8 7 := by
  unfold monic8
  apply (isMonicOfDegree_X_pow _ 7).add_right
  compute_degree!

theorem p8_irreducible : Irreducible P8 := by
  have hf : residue8 ∣ (X : (ZMod 17)[X])^(17^7)-X := (step_pow (n := 6) (step_pow (n := 5) (step_pow (n := 4) (step_pow (n := 3) (step_pow (n := 2) (step_pow (n := 1) (show residue8 ∣ (X : (ZMod 17)[X])^(17^1) - iterate8_1 from step8_0) step8_1) step8_2) step8_3) step8_4) step8_5) step8_6)
  have hi := prime_degree_seven (p := 17) degree_residue8 coprime8 hf
  have hp : (17 : (ZMod 17)[X]) = 0 := CharP.cast_eq_zero _ _
  have he : monic8.map (Int.castRingHom (ZMod 17)) = residue8 := by
    calc
      _ = residue8 + 17*((824) * X^6 + (578259) * X^5 + (461866888) * X^4 + (388062927450) * X^3 + (1490161641409355) * X^2 + (-144115188075855872) * X^1 + (-143233542219391812548)) := by
        simp only [monic8, residue8, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_neg]
        ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hz := Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 17))
    monic8 degree_monic8.monic (he.symm ▸ hi)
  have hq := (degree_monic8.monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hz
  have hs : P8.comp (C (1/2048 : ℚ)*X)*C (2048^6 : ℚ) = monic8.map (algebraMap ℤ ℚ) := by
    simp only [P8, monic8, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_neg,
      sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp, ofNat_comp]
    calc
      _ = C ((2048 : ℚ)*(1/2048)^7*2048^6)*X^7 + C ((14016 : ℚ)*(1/2048)^6*2048^6)*X^6 + C ((4800 : ℚ)*(1/2048)^5*2048^6)*X^5 + C ((1872 : ℚ)*(1/2048)^4*2048^6)*X^4 + C ((768 : ℚ)*(1/2048)^3*2048^6)*X^3 + C ((1440 : ℚ)*(1/2048)^2*2048^6)*X^2 + C ((-68 : ℚ)*(1/2048)^1*2048^6)*X^1 + C ((-33 : ℚ)*(1/2048)^0*2048^6)*X^0 := by
        simp only [map_mul, map_pow, map_neg]
        ring
      _ = _ := by norm_num [C_ofNat, map_neg] <;> ring
  rw [← hs] at hq
  have hu : IsUnit (C (2048^6 : ℚ)) := IsUnit.map C (isUnit_iff_ne_zero.2 (by norm_num))
  exact (Polynomial.irreducible_comp_iff.mp ((irreducible_mul_isUnit hu).mp hq)).1

#print axioms p8_irreducible

end WernerStage13
