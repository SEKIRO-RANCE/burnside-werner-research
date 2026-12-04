import EndpointDegreeSeven

open Polynomial

namespace WernerStage13

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

private noncomputable def residue29w : (ZMod 5)[X] := X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))
private noncomputable def monic29w : ℤ[X] := X^7 + ((-2179872) * X^6 + (19996248432) * X^5 + (-898801830963840) * X^4 + (5938413162346119936) * X^3 + (-1576032570310441296230400) * X^2 + (-2085364269499567644737499136) * X^1 + (100857865300890165570132802916352))
private noncomputable def short29w_0_2 : (ZMod 5)[X] := (1) * X^2

private theorem step29w_0_2 : residue29w ∣ X^2 - short29w_0_2 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ X*X-short29w_0_2 := by
    refine ⟨(0), ?_⟩
    unfold residue29w short29w_0_2
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * (0) + 5*(0) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short29w_0_4 : (ZMod 5)[X] := (1) * X^4

private theorem step29w_0_4 : residue29w ∣ X^4 - short29w_0_4 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_0_2*short29w_0_2-short29w_0_4 := by
    refine ⟨(0), ?_⟩
    unfold residue29w short29w_0_2 short29w_0_4
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * (0) + 5*(0) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_0_2 step29w_0_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def iterate29w_1 : (ZMod 5)[X] := (1) * X^5

private theorem step29w_0 : residue29w ∣ X^5 - iterate29w_1 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_0_4*X-iterate29w_1 := by
    refine ⟨(0), ?_⟩
    unfold residue29w short29w_0_4 iterate29w_1
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * (0) + 5*(0) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_0_4 (show residue29w ∣ X^1-X by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+1=5 by decide] using hb
private noncomputable def short29w_1_2 : (ZMod 5)[X] := (-2) * X^5 + (-1) * X^4 + (-2) * X^2 + (1) * X^1

private theorem step29w_1_2 : residue29w ∣ iterate29w_1^2 - short29w_1_2 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ iterate29w_1*iterate29w_1-short29w_1_2 := by
    refine ⟨((1) * X^3 + (2) * X^2 + (2) * X^1), ?_⟩
    unfold residue29w iterate29w_1 short29w_1_2
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((1) * X^3 + (2) * X^2 + (2) * X^1) + 5*((-1) * X^6 + (-1) * X^1) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short29w_1_4 : (ZMod 5)[X] := (-2) * X^6 + (1) * X^4 + (2) * X^3 + (-1) * X^2 + (-1) * X^1 + (-1)

private theorem step29w_1_4 : residue29w ∣ iterate29w_1^4 - short29w_1_4 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_1_2*short29w_1_2-short29w_1_4 := by
    refine ⟨((-1) * X^3 + (2) * X^2 + (2) * X^1 + (-2)), ?_⟩
    unfold residue29w short29w_1_2 short29w_1_4
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((-1) * X^3 + (2) * X^2 + (2) * X^1 + (-2)) + 5*((1) * X^10 + (1) * X^8 + (2) * X^7 + (-1) * X^6 + (-1) * X^1 + (1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_1_2 step29w_1_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def iterate29w_2 : (ZMod 5)[X] := (1) * X^4 + (2) * X^1

private theorem step29w_1 : residue29w ∣ iterate29w_1^5 - iterate29w_2 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_1_4*iterate29w_1-iterate29w_2 := by
    refine ⟨((-2) * X^4 + (1) * X^3 + (2) * X^2 + (-1) * X^1), ?_⟩
    unfold residue29w short29w_1_4 iterate29w_1 iterate29w_2
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((-2) * X^4 + (1) * X^3 + (2) * X^2 + (-1) * X^1) + 5*((-1) * X^10 + (1) * X^9 + (1) * X^8 + (-1) * X^7 + (-1) * X^5 + (1) * X^4 + (-1) * X^2) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_1_4 (show residue29w ∣ iterate29w_1^1-iterate29w_1 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+1=5 by decide] using hb
private noncomputable def short29w_2_2 : (ZMod 5)[X] := (2) * X^6 + (-1) * X^4 + (-2) * X^3 + (1)

private theorem step29w_2_2 : residue29w ∣ iterate29w_2^2 - short29w_2_2 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ iterate29w_2*iterate29w_2-short29w_2_2 := by
    refine ⟨((1) * X^1 + (2)), ?_⟩
    unfold residue29w iterate29w_2 short29w_2_2
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((1) * X^1 + (2)) + 5*((1) * X^2 + (-1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short29w_2_4 : (ZMod 5)[X] := (-2) * X^6 + (2) * X^5 + (-1) * X^4 + (-1) * X^2 + (-2) * X^1 + (2)

private theorem step29w_2_4 : residue29w ∣ iterate29w_2^4 - short29w_2_4 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_2_2*short29w_2_2-short29w_2_4 := by
    refine ⟨((-1) * X^5 + (-2) * X^4 + (-1) * X^3 + (-1) * X^2 + (2) * X^1 + (2)), ?_⟩
    unfold residue29w short29w_2_2 short29w_2_4
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((-1) * X^5 + (-2) * X^4 + (-1) * X^3 + (-1) * X^2 + (2) * X^1 + (2)) + 5*((1) * X^12 + (-1) * X^10 + (-1) * X^9 + (2) * X^7 + (2) * X^6 + (-1) * X^5 + (-1) * X^3 + (1) * X^2 + (-1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_2_2 step29w_2_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def iterate29w_3 : (ZMod 5)[X] := (-2) * X^6 + (2) * X^5 + (1) * X^4 + (2) * X^3 + (-1) * X^2 + (-1) * X^1 + (-1)

private theorem step29w_2 : residue29w ∣ iterate29w_2^5 - iterate29w_3 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_2_4*iterate29w_2-iterate29w_3 := by
    refine ⟨((-2) * X^3 + (-2) * X^2 + (-1) * X^1 + (-2)), ?_⟩
    unfold residue29w short29w_2_4 iterate29w_2 iterate29w_3
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((-2) * X^3 + (-2) * X^2 + (-1) * X^1 + (-2)) + 5*((1) * X^6 + (1) * X^1 + (1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_2_4 (show residue29w ∣ iterate29w_2^1-iterate29w_2 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+1=5 by decide] using hb
private noncomputable def short29w_3_2 : (ZMod 5)[X] := (2) * X^6 + (-1) * X^5 + (2) * X^4 + (-2) * X^2 + (1) * X^1 + (-2)

private theorem step29w_3_2 : residue29w ∣ iterate29w_3^2 - short29w_3_2 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ iterate29w_3*iterate29w_3-short29w_3_2 := by
    refine ⟨((-1) * X^5 + (2) * X^3 + (-1)), ?_⟩
    unfold residue29w iterate29w_3 short29w_3_2
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((-1) * X^5 + (2) * X^3 + (-1)) + 5*((1) * X^12 + (-2) * X^11 + (2) * X^8 + (1) * X^7 + (-1) * X^6 + (-1) * X^5 + (-1) * X^4 + (-1) * X^3 + (1) * X^2 + (1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short29w_3_4 : (ZMod 5)[X] := (-2) * X^6 + (1) * X^4 + (-2) * X^2 + (-2) * X^1 + (1)

private theorem step29w_3_4 : residue29w ∣ iterate29w_3^4 - short29w_3_4 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_3_2*short29w_3_2-short29w_3_4 := by
    refine ⟨((-1) * X^5 + (-1) * X^4 + (-1) * X^3 + (1) * X^2 + (1) * X^1 + (-1)), ?_⟩
    unfold residue29w short29w_3_2 short29w_3_4
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((-1) * X^5 + (-1) * X^4 + (-1) * X^3 + (1) * X^2 + (1) * X^1 + (-1)) + 5*((1) * X^12 + (-1) * X^11 + (2) * X^10 + (-1) * X^9 + (2) * X^7 + (-4) * X^6 + (2) * X^5 + (-1) * X^4 + (2) * X^2 + (-1) * X^1 + (1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_3_2 step29w_3_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def iterate29w_4 : (ZMod 5)[X] := (-2) * X^6 + (2) * X^5 + (1) * X^4 + (-1) * X^2 + (2) * X^1 + (2)

private theorem step29w_3 : residue29w ∣ iterate29w_3^5 - iterate29w_4 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_3_4*iterate29w_3-iterate29w_4 := by
    refine ⟨((-1) * X^5 + (-1) * X^4 + (1) * X^3 + (2) * X^2 + (1)), ?_⟩
    unfold residue29w short29w_3_4 iterate29w_3 iterate29w_4
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((-1) * X^5 + (-1) * X^4 + (1) * X^3 + (2) * X^2 + (1)) + 5*((1) * X^12 + (-1) * X^11 + (-1) * X^10 + (2) * X^8 + (-1) * X^6 + (-2) * X^5 + (1) * X^3 + (-1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_3_4 (show residue29w ∣ iterate29w_3^1-iterate29w_3 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+1=5 by decide] using hb
private noncomputable def short29w_4_2 : (ZMod 5)[X] := (-1) * X^4 + (2) * X^3 + (2) * X^2 + (-2)

private theorem step29w_4_2 : residue29w ∣ iterate29w_4^2 - short29w_4_2 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ iterate29w_4*iterate29w_4-short29w_4_2 := by
    refine ⟨((-1) * X^5 + (2) * X^3 + (-2) * X^2 + (-2) * X^1 + (-2)), ?_⟩
    unfold residue29w iterate29w_4 short29w_4_2
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((-1) * X^5 + (2) * X^3 + (-2) * X^2 + (-2) * X^1 + (-2)) + 5*((1) * X^12 + (-2) * X^11 + (2) * X^9 + (-2) * X^7 + (-1) * X^6 + (4) * X^5 + (2) * X^4 + (-2) * X^3 + (2) * X^1 + (2)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short29w_4_4 : (ZMod 5)[X] := (-1) * X^6 + (2) * X^5 + (2) * X^4 + (-1) * X^3 + (-2) * X^2 + (1) * X^1 + (-2)

private theorem step29w_4_4 : residue29w ∣ iterate29w_4^4 - short29w_4_4 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_4_2*short29w_4_2-short29w_4_4 := by
    refine ⟨((1) * X^1 + (-2)), ?_⟩
    unfold residue29w short29w_4_2 short29w_4_4
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((1) * X^1 + (-2)) + 5*((-1) * X^6 + (2) * X^5 + (1) * X^4 + (-1) * X^3 + (-1) * X^2 + (-1) * X^1 + (2)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_4_2 step29w_4_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def iterate29w_5 : (ZMod 5)[X] := (-1) * X^6 + (-1) * X^5 + (-2) * X^4 + (-1) * X^3 + (1) * X^2 + (1) * X^1 + (-1)

private theorem step29w_4 : residue29w ∣ iterate29w_4^5 - iterate29w_5 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_4_4*iterate29w_4-iterate29w_5 := by
    refine ⟨((2) * X^5 + (-2) * X^4 + (1) * X^3 + (-1) * X^2 + (-1) * X^1 + (1)), ?_⟩
    unfold residue29w short29w_4_4 iterate29w_4 iterate29w_5
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((2) * X^5 + (-2) * X^4 + (1) * X^3 + (-1) * X^2 + (-1) * X^1 + (1)) + 5*((-2) * X^10 + (3) * X^9 + (-2) * X^7 + (2) * X^6 + (2) * X^4 + (-2) * X^3 + (-1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_4_4 (show residue29w ∣ iterate29w_4^1-iterate29w_4 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+1=5 by decide] using hb
private noncomputable def short29w_5_2 : (ZMod 5)[X] := (1) * X^6 + (2) * X^5 + (-1) * X^3 + (-1) * X^1

private theorem step29w_5_2 : residue29w ∣ iterate29w_5^2 - short29w_5_2 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ iterate29w_5*iterate29w_5-short29w_5_2 := by
    refine ⟨((1) * X^5 + (-1) * X^4 + (1) * X^3 + (1) * X^1 + (-2)), ?_⟩
    unfold residue29w iterate29w_5 short29w_5_2
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((1) * X^5 + (-1) * X^4 + (1) * X^3 + (1) * X^1 + (-2)) + 5*((1) * X^11 + (2) * X^9 + (1) * X^7 + (-2) * X^6 + (-1) * X^5 + (1) * X^4 + (1) * X^3 + (-1) * X^1 + (1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short29w_5_4 : (ZMod 5)[X] := (2) * X^6 + (2) * X^5 + (-1) * X^4 + (2) * X^3 + (-2) * X^2 + (-1) * X^1 + (2)

private theorem step29w_5_4 : residue29w ∣ iterate29w_5^4 - short29w_5_4 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_5_2*short29w_5_2-short29w_5_4 := by
    refine ⟨((1) * X^5 + (1) * X^4 + (-1) * X^3 + (-1) * X^2 + (-1)), ?_⟩
    unfold residue29w short29w_5_2 short29w_5_4
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((1) * X^5 + (1) * X^4 + (-1) * X^3 + (-1) * X^2 + (-1)) + 5*((1) * X^11 + (1) * X^10 + (-1) * X^9 + (-1) * X^8 + (-1) * X^6 + (1) * X^2) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_5_2 step29w_5_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb
private noncomputable def iterate29w_6 : (ZMod 5)[X] := (1) * X^5 + (-1) * X^4 + (-1) * X^3 + (1) * X^2 + (2)

private theorem step29w_5 : residue29w ∣ iterate29w_5^5 - iterate29w_6 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_5_4*iterate29w_5-iterate29w_6 := by
    refine ⟨((-2) * X^5 + (2) * X^4 + (-2) * X^3 + (-2) * X^1 + (-2)), ?_⟩
    unfold residue29w short29w_5_4 iterate29w_5 iterate29w_6
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((-2) * X^5 + (2) * X^4 + (-2) * X^3 + (-2) * X^1 + (-2)) + 5*((-2) * X^11 + (1) * X^10 + (-3) * X^9 + (2) * X^8 + (2) * X^5 + (-1) * X^4 + (1) * X^1) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_5_4 (show residue29w ∣ iterate29w_5^1-iterate29w_5 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+1=5 by decide] using hb
private noncomputable def short29w_6_2 : (ZMod 5)[X] := (1) * X^5 + (1) * X^4 + (1) * X^3 + (1) * X^2 + (-1) * X^1 + (-2)

private theorem step29w_6_2 : residue29w ∣ iterate29w_6^2 - short29w_6_2 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ iterate29w_6*iterate29w_6-short29w_6_2 := by
    refine ⟨((1) * X^3 + (2) * X^1 + (-2)), ?_⟩
    unfold residue29w iterate29w_6 short29w_6_2
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((1) * X^3 + (2) * X^1 + (-2)) + 5*((-1) * X^8 + (2) * X^7 + (-2) * X^6 + (1) * X^5 + (-1) * X^4 + (-1) * X^3 + (1) * X^2 + (-1) * X^1 + (2)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  simpa only [pow_two] using hr
private noncomputable def short29w_6_4 : (ZMod 5)[X] := (-1) * X^5 + (2) * X^4 + (2) * X^3 + (-2) * X^2 + (1)

private theorem step29w_6_4 : residue29w ∣ iterate29w_6^4 - short29w_6_4 := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_6_2*short29w_6_2-short29w_6_4 := by
    refine ⟨((1) * X^3 + (-1) * X^2 + (-1) * X^1 + (-1)), ?_⟩
    unfold residue29w short29w_6_2 short29w_6_4
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((1) * X^3 + (-1) * X^2 + (-1) * X^1 + (-1)) + 5*((1) * X^9 + (1) * X^7 + (-1) * X^4 + (-2) * X^3 + (1) * X^1 + (1)) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_6_2 step29w_6_2) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 2+2=4 by decide] using hb

private theorem step29w_6 : residue29w ∣ iterate29w_6^5 - X := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have hr : residue29w ∣ short29w_6_4*iterate29w_6-X := by
    refine ⟨((-1) * X^3 + (1) * X^2 + (1)), ?_⟩
    unfold residue29w short29w_6_4 iterate29w_6
    calc
      _ = (X^7 + ((-2) * X^6 + (2) * X^5 + (1) * X^3 + (-1) * X^1 + (2))) * ((-1) * X^3 + (1) * X^2 + (1)) + 5*((1) * X^8 + (-2) * X^7 + (1) * X^6 + (1) * X^3 + (-1) * X^2) := by ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hb := dvd_add (dvd_mul_difference step29w_6_4 (show residue29w ∣ iterate29w_6^1-iterate29w_6 by simp)) hr
  simpa only [sub_add_sub_cancel, ← pow_add, show 4+1=5 by decide] using hb

private theorem coprime29w : IsCoprime residue29w (X^5-X) := by
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  obtain ⟨q,hq⟩ := step29w_0
  have hB : ((-2) * X^4 + (2) * X^3 + (-1) * X^2 + (-2))*residue29w + ((2) * X^6 + (-1) * X^5 + (-1) * X^4 + (-1) * X^3 + (-2) * X^2 + (-2) * X^1 + (2))*(iterate29w_1-X) = 1 := by
    calc
      _ = (1 : (ZMod 5)[X]) + 5*((1) * X^10 + (-2) * X^9 + (1) * X^8 + (-2) * X^7 + (1) * X^6 + (-1) * X^4 + (1) * X^3 + (-1)) := by
        unfold residue29w iterate29w_1
        ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  refine ⟨((-2) * X^4 + (2) * X^3 + (-1) * X^2 + (-2)) - ((2) * X^6 + (-1) * X^5 + (-1) * X^4 + (-1) * X^3 + (-2) * X^2 + (-2) * X^1 + (2))*q, ((2) * X^6 + (-1) * X^5 + (-1) * X^4 + (-1) * X^3 + (-2) * X^2 + (-2) * X^1 + (2)), ?_⟩
  linear_combination hB + ((2) * X^6 + (-1) * X^5 + (-1) * X^4 + (-1) * X^3 + (-2) * X^2 + (-2) * X^1 + (2))*hq

private theorem degree_residue29w : IsMonicOfDegree residue29w 7 := by
  unfold residue29w
  apply (isMonicOfDegree_X_pow _ 7).add_right
  compute_degree!

private theorem degree_monic29w : IsMonicOfDegree monic29w 7 := by
  unfold monic29w
  apply (isMonicOfDegree_X_pow _ 7).add_right
  compute_degree!

theorem p29w_irreducible : Irreducible P29w := by
  have hf : residue29w ∣ (X : (ZMod 5)[X])^(5^7)-X := (step_pow (n := 6) (step_pow (n := 5) (step_pow (n := 4) (step_pow (n := 3) (step_pow (n := 2) (step_pow (n := 1) (show residue29w ∣ (X : (ZMod 5)[X])^(5^1) - iterate29w_1 from step29w_0) step29w_1) step29w_2) step29w_3) step29w_4) step29w_5) step29w_6)
  have hi := prime_degree_seven (p := 5) degree_residue29w coprime29w hf
  have hp : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ _
  have he : monic29w.map (Int.castRingHom (ZMod 5)) = residue29w := by
    calc
      _ = residue29w + 5*((-435974) * X^6 + (3999249686) * X^5 + (-179760366192768) * X^4 + (1187682632469223987) * X^3 + (-315206514062088259246080) * X^2 + (-417072853899913528947499827) * X^1 + (20171573060178033114026560583270)) := by
        simp only [monic29w, residue29w, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_neg]
        ring
      _ = _ := by simp only [hp, zero_mul, add_zero]
  have hz := Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5))
    monic29w degree_monic29w.monic (he.symm ▸ hi)
  have hq := (degree_monic29w.monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hz
  have hs : P29w.comp (C (1/97556 : ℚ)*X)*C (97556^6 : ℚ) = monic29w.map (algebraMap ℤ ℚ) := by
    simp only [P29w, monic29w, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_neg,
      sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp, ofNat_comp]
    calc
      _ = C ((97556 : ℚ)*(1/97556)^7*97556^6)*X^7 + C ((-2179872 : ℚ)*(1/97556)^6*97556^6)*X^6 + C ((204972 : ℚ)*(1/97556)^5*97556^6)*X^5 + C ((-94440 : ℚ)*(1/97556)^4*97556^6)*X^4 + C ((6396 : ℚ)*(1/97556)^3*97556^6)*X^3 + C ((-17400 : ℚ)*(1/97556)^2*97556^6)*X^2 + C ((-236 : ℚ)*(1/97556)^1*97556^6)*X^1 + C ((117 : ℚ)*(1/97556)^0*97556^6)*X^0 := by
        simp only [map_mul, map_pow, map_neg]
        ring
      _ = _ := by norm_num [C_ofNat, map_neg] <;> ring
  rw [← hs] at hq
  have hu : IsUnit (C (97556^6 : ℚ)) := IsUnit.map C (isUnit_iff_ne_zero.2 (by norm_num))
  exact (Polynomial.irreducible_comp_iff.mp ((irreducible_mul_isUnit hu).mp hq)).1

#print axioms p29w_irreducible

end WernerStage13
