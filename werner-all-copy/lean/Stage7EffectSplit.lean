import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing

open Matrix
open scoped ComplexOrder MatrixOrder

namespace WernerStage7

private theorem normalized_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D E : Matrix ι ι ℂ) (hD : D.PosSemidef) (hE : E.PosSemidef) (h : D+E = 1) :
    (D-Dᴴ*D*D).PosSemidef ∧ (E-Dᴴ*E*D).PosSemidef ∧ (D-Dᴴ*E*D).PosSemidef := by
  have he : E = 1-D := by rw [← h]; noncomm_ring
  have hDED : (D*E*D).PosSemidef := by simpa only [hD.isHermitian.eq] using hE.mul_mul_conjTranspose_same D
  have hEDE : (E*D*E).PosSemidef := by simpa only [hE.isHermitian.eq] using hD.mul_mul_conjTranspose_same E
  have hDDD : (D*D*D).PosSemidef := by simpa only [hD.isHermitian.eq] using hD.mul_mul_conjTranspose_same D
  have hEE : (E*E).PosSemidef := by simpa only [hE.isHermitian.eq] using posSemidef_conjTranspose_mul_self E
  simp only [hD.isHermitian.eq]
  refine ⟨?_, ?_, ?_⟩
  · convert (hDED.add hDED).add hEDE using 1
    rw [he]
    noncomm_ring
  · convert hEE.add hEDE using 1
    rw [he]
    noncomm_ring
  · convert (hDDD.add hDED).add hEDE using 1
    rw [he]
    noncomm_ring

/-- Positive-definite joint support admits a two-effect split with the needed population dominance. -/
theorem soft_effect_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E0 E1 : Matrix ι ι ℂ) (h0 : E0.PosSemidef) (h1 : E1.PosSemidef)
    (h01 : (E0+E1).PosDef) : ∃ A B : Matrix ι ι ℂ, A+B = 1 ∧
      (E0-Aᴴ*E0*A).PosSemidef ∧ (E1-Aᴴ*E1*A).PosSemidef ∧
      (E0-Bᴴ*E0*B).PosSemidef ∧ (E1-Bᴴ*E1*B).PosSemidef ∧
      (E0-Aᴴ*E1*A).PosSemidef ∧ (E1-Bᴴ*E0*B).PosSemidef := by
  obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h01.posSemidef.nonneg
  have hs : Gᴴ*G = E0+E1 := by simpa only [star_eq_conjTranspose] using hG.symm
  have hdet : IsUnit G.det := by
    have hu : IsUnit ((Gᴴ*G).det) := by rw [hs]; exact (Matrix.isUnit_iff_isUnit_det _).mp h01.isUnit
    rw [Matrix.det_mul] at hu
    exact (IsUnit.mul_iff.mp hu).2
  have hGL := Matrix.nonsing_inv_mul G hdet
  have hGR := Matrix.mul_nonsing_inv G hdet
  have hGLs : Gᴴ * (G⁻¹)ᴴ = 1 := by simpa using congrArg Matrix.conjTranspose hGL
  have hGRs : (G⁻¹)ᴴ * Gᴴ = 1 := by simpa using congrArg Matrix.conjTranspose hGR
  let D := (G⁻¹)ᴴ*E0*G⁻¹
  let E := (G⁻¹)ᴴ*E1*G⁻¹
  have hD : D.PosSemidef := h0.conjTranspose_mul_mul_same _
  have hE : E.PosSemidef := h1.conjTranspose_mul_mul_same _
  have hDE : D+E = 1 := by
    calc
      _ = (G⁻¹)ᴴ*(E0+E1)*G⁻¹ := by dsimp [D,E]; noncomm_ring
      _ = ((G⁻¹)ᴴ*Gᴴ)*(G*G⁻¹) := by rw [← hs]; noncomm_ring
      _ = _ := by rw [hGRs,hGR, one_mul]
  let A := G⁻¹*D*G
  let B := G⁻¹*E*G
  have hab : A+B = 1 := by
    calc
      _ = G⁻¹*(D+E)*G := by dsimp [A,B]; noncomm_ring
      _ = 1 := by rw [hDE, mul_one, hGL]
  have recover (F : Matrix ι ι ℂ) : Gᴴ * ((G⁻¹)ᴴ * F * G⁻¹) * G = F := by
    calc
      _ = (Gᴴ*(G⁻¹)ᴴ)*F*(G⁻¹*G) := by noncomm_ring
      _ = _ := by rw [hGLs,hGL, one_mul, mul_one]
  have lift (W X Y : Matrix ι ι ℂ) (hX : (X-Wᴴ*Y*W).PosSemidef) :
      (Gᴴ*X*G-(G⁻¹*W*G)ᴴ*(Gᴴ*Y*G)*(G⁻¹*W*G)).PosSemidef := by
    convert hX.conjTranspose_mul_mul_same G using 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      _ = Gᴴ*X*G - Gᴴ*Wᴴ*((G⁻¹)ᴴ*Gᴴ)*Y*(G*G⁻¹)*W*G := by noncomm_ring
      _ = _ := by rw [hGRs,hGR]; noncomm_ring
  obtain ⟨p0,p1,p2⟩ := normalized_split D E hD hE hDE
  obtain ⟨q0,q1,q2⟩ := normalized_split E D hE hD (by rw [add_comm,hDE])
  have r0 : Gᴴ*D*G = E0 := recover E0
  have r1 : Gᴴ*E*G = E1 := recover E1
  refine ⟨A,B,hab,?_,?_,?_,?_,?_,?_⟩
  · simpa only [r0,A] using lift D D D p0
  · simpa only [r0,r1,A] using lift D E E p1
  · simpa only [r0,r1,B] using lift E D D q1
  · simpa only [r1,B] using lift E E E q0
  · simpa only [r0,r1,A] using lift D D E p2
  · simpa only [r0,r1,B] using lift E E D q2

end WernerStage7
