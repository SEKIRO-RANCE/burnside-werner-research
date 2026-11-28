import Challenge
import Stage7BellAssembly
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev TwirlBranch := Fin 3 × Fin 4

/-- Pauli operations followed by three Clifford rotations, at common squared norm four. -/
private def twirlLocalInt (i : TwirlBranch) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  let ops : Fin 3 → Fin 4 → Matrix (Fin 2) (Fin 2) GaussianInt := ![
  ![!![2, 0; 0, 2], !![0, 2; 2, 0], !![2, 0; 0, -2], !![0, -2; 2, 0]],
  ![!![⟨1,1⟩, ⟨1,1⟩; ⟨-1,1⟩, ⟨1,-1⟩], !![⟨1,1⟩, ⟨1,1⟩; ⟨1,-1⟩, ⟨-1,1⟩], !![⟨1,1⟩, ⟨-1,-1⟩; ⟨-1,1⟩, ⟨-1,1⟩], !![⟨1,1⟩, ⟨-1,-1⟩; ⟨1,-1⟩, ⟨1,-1⟩]],
  ![!![⟨1,1⟩, ⟨1,-1⟩; ⟨1,1⟩, ⟨-1,1⟩], !![⟨1,-1⟩, ⟨1,1⟩; ⟨-1,1⟩, ⟨1,1⟩], !![⟨1,1⟩, ⟨-1,1⟩; ⟨1,1⟩, ⟨1,-1⟩], !![⟨1,-1⟩, ⟨-1,-1⟩; ⟨-1,1⟩, ⟨-1,-1⟩]]]
  ops i.1 i.2

def twirlLocal (i : TwirlBranch) : Square (Fin 2) :=
  (twirlLocalInt i).map GaussianInt.toComplex

private def twirlEntryInt (i : TwirlBranch) (p q : Qubit) : GaussianInt :=
  twirlLocalInt i p.1 q.1 * star (twirlLocalInt i p.2 q.2)

private def phiIndex {R : Type*} [Zero R] [One R] (i : Qubit) : R := delta i.1 i.2

noncomputable def bellComplex (T : Square Qubit) : ℂ :=
  (∑ p, ∑ q, (phiIndex p : ℂ) * phiIndex q * T p q) / 2

private lemma twirl_coefficient :
    ∀ i j p q : Qubit, (∑ r : TwirlBranch, twirlEntryInt r i p * star (twirlEntryInt r j q)) =
      (48 : GaussianInt) * phiIndex i * phiIndex j * phiIndex p * phiIndex q +
      16 * (2 * delta p q - phiIndex p * phiIndex q) * (2 * delta i j - phiIndex i * phiIndex j) := by
  rintro ⟨i₀,i₁⟩
  fin_cases i₀ <;> fin_cases i₁ <;> decide

def twirlRaw (T : Square Qubit) : Square Qubit :=
  ∑ r : TwirlBranch, let K := twirlLocal r ⊗ₖ (twirlLocal r).map star; K * T * Kᴴ

private theorem twirl_entry_cast (r : TwirlBranch) (p q : Qubit) :
    (twirlLocal r ⊗ₖ (twirlLocal r).map star) p q = (twirlEntryInt r p q : ℂ) := by
  change (twirlLocalInt r p.1 q.1 : ℂ) * star (twirlLocalInt r p.2 q.2 : ℂ) =
    ((twirlLocalInt r p.1 q.1 * star (twirlLocalInt r p.2 q.2) : GaussianInt) : ℂ)
  rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_star]
  rfl

private theorem twirl_coeff_cast (i j p q : Qubit) :
    (∑ r : TwirlBranch, GaussianInt.toComplex (twirlEntryInt r i p) *
      star (GaussianInt.toComplex (twirlEntryInt r j q))) =
      (48 : ℂ) * phiIndex i * phiIndex j * phiIndex p * phiIndex q +
      16 * (2 * delta p q - phiIndex p * phiIndex q) * (2 * delta i j - phiIndex i * phiIndex j) := by
  have h := congrArg GaussianInt.toComplex (twirl_coefficient i j p q)
  simpa [phiIndex, delta, GaussianInt.toComplex_star, GaussianInt.toComplex_zero,
    GaussianInt.toComplex_one, apply_ite GaussianInt.toComplex, map_ofNat] using h

private theorem trace_delta (T : Square Qubit) :
    (∑ p : Qubit, ∑ q : Qubit, delta p q * T p q) = T.trace := by
  simp [delta, ite_mul, Matrix.trace]

theorem twirl_raw_entry (T : Square Qubit) (i j : Qubit) :
    twirlRaw T i j =
      96 * bellComplex T * phiIndex i * phiIndex j +
        32 * (T.trace - bellComplex T) * (2 * delta i j - phiIndex i * phiIndex j) := by
  let K (r : TwirlBranch) := twirlLocal r ⊗ₖ (twirlLocal r).map star
  rw [twirlRaw, Matrix.sum_apply]
  change (∑ r, ∑ q, (∑ p, K r i p * T p q) * star (K r j q)) = _
  simp_rw [Finset.sum_mul]
  let F (r : TwirlBranch) (p q : Qubit) := K r i p * T p q * star (K r j q)
  have hre : (∑ r, ∑ q, ∑ p, K r i p * T p q * star (K r j q)) =
      ∑ p, ∑ q, (∑ r, K r i p * star (K r j q)) * T p q := by
    calc
      _ = ∑ q : Qubit, ∑ r : TwirlBranch, ∑ p : Qubit, F r p q := Finset.sum_comm
      _ = ∑ q : Qubit, ∑ p : Qubit, ∑ r : TwirlBranch, F r p q :=
        Finset.sum_congr rfl (fun q _ => Finset.sum_comm)
      _ = ∑ p : Qubit, ∑ q : Qubit, ∑ r : TwirlBranch, F r p q := Finset.sum_comm
      _ = _ := by
        simp_rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [F]
        ring
  rw [hre]
  simp only [K, twirl_entry_cast, twirl_coeff_cast]
  let x : ℂ := phiIndex i * phiIndex j
  let y : ℂ := 2 * delta i j - phiIndex i * phiIndex j
  calc
    _ = ∑ p, ∑ q, (48*x*((phiIndex p : ℂ)*phiIndex q*T p q) +
        16*y*(2*(delta p q*T p q) - (phiIndex p*phiIndex q*T p q))) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      dsimp [x,y]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, trace_delta, bellComplex]
      dsimp [x,y]
      ring

noncomputable def bellProjector : Square Qubit := fun i j => (1 / 2 : ℂ) * phiIndex i * phiIndex j

noncomputable def isotropicComplex (t f : ℂ) : Square Qubit :=
  ((t-f)/3) • (1 : Square Qubit) + (f-(t-f)/3) • bellProjector

theorem twirl_raw_isotropic (T : Square Qubit) :
    twirlRaw T = (192 : ℂ) • isotropicComplex T.trace (bellComplex T) := by
  apply Matrix.ext
  intro i j
  rw [twirl_raw_entry]
  have hd : (1 : Square Qubit) i j = delta i j := by simp [Matrix.one_apply, delta]
  change _ = 192 * (((T.trace-bellComplex T)/3) * (1 : Square Qubit) i j +
    (bellComplex T-(T.trace-bellComplex T)/3) * ((1/2 : ℂ) * phiIndex i * phiIndex j))
  rw [hd]
  ring

theorem re_bellComplex (T : Square Qubit) : (bellComplex T).re = bellNumerator T := by
  unfold bellComplex bellNumerator
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, phiIndex, delta]
  norm_num [Complex.div_re, Complex.normSq]
  ring

theorem trace_real_of_psd (T : Square Qubit) (hT : T.PosSemidef) :
    Complex.ofReal T.trace.re = T.trace := by
  apply Complex.ext
  · rfl
  · have hd (i : Qubit) : (T i i).im = 0 :=
      (Complex.nonneg_iff.mp (hT.diag_nonneg (i := i))).2.symm
    simp [Matrix.trace, hd]

theorem bellComplex_real_of_psd (T : Square Qubit) (hT : T.PosSemidef) :
    Complex.ofReal (bellNumerator T) = bellComplex T := by
  let u : Qubit → ℂ := fun i => phiIndex i
  have hu (i : Qubit) : star (u i) = u i := by
    by_cases h : i.1 = i.2 <;> simp [u,phiIndex,delta,h]
  have hh : bellComplex T = (1 / 2 : ℂ) * (star u ⬝ᵥ T.mulVec u) := by
    change (∑ p, ∑ q, u p * u q * T p q) / 2 =
      (1 / 2 : ℂ) * (∑ p, star (u p) * (∑ q, T p q * u q))
    calc
      _ = (1 / 2 : ℂ) * (∑ p : Qubit, ∑ q : Qubit, u p * u q * T p q) := by ring
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        rw [hu, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
  have hp := hT.dotProduct_mulVec_nonneg u
  have him := (Complex.nonneg_iff.mp hp).2
  apply Complex.ext
  · exact (re_bellComplex T).symm
  · rw [Complex.ofReal_im, hh, Complex.mul_im, ← him]
    norm_num

end WernerStage7
