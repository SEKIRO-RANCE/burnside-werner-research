module

public import RankTwoImports20
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix WernerStage18
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage20

set_option allowUnsafeReducibility true in
attribute [local reducible] WernerStage18.TwoInputs

variable {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]

def regroup {i j a b : Type*} : ((i × j) × (a × b)) ≃ ((i × a) × (j × b)) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv := by rintro ⟨⟨_,_⟩,_,_⟩; rfl
  right_inv := by rintro ⟨⟨_,_⟩,_,_⟩; rfl

noncomputable def jointChoi {i j k l a b : Type*}
    (L : Matrix (i × a) (k × a) ℂ) (M : Matrix (j × b) (l × b) ℂ) :
    Matrix ((i × j) × (a × b)) ((k × l) × (a × b)) ℂ :=
  (L ⊗ₖ M).submatrix regroup regroup

noncomputable def sourceLift {i o : Type*} [DecidableEq o] (s : i → ℂ) :
    Matrix (i × o) o ℂ := fun x y => s x.1 * (1 : Matrix o o ℂ) x.2 y

def outputPartialTranspose {i o : Type*} (A : Matrix (i × o) (i × o) ℂ) :
    Matrix (i × o) (i × o) ℂ := fun x y => A (x.1,y.2) (y.1,x.2)

private noncomputable def inputLift {i k o : Type*} [DecidableEq o] (T : Matrix i k ℂ) :
    Matrix (i × o) (k × o) ℂ := T ⊗ₖ (1 : Matrix o o ℂ)

private theorem pull_entry {i k o : Type*} [Fintype i] [Fintype o] [DecidableEq o]
    (T : Matrix i k ℂ) (A : Matrix (i × o) (i × o) ℂ) (x y : k × o) :
    ((inputLift (o := o) T)ᴴ * A * inputLift (o := o) T) x y =
      ∑ p : i, ∑ q : i, star (T p x.1) * A (p,x.2) (q,y.2) * T q y.1 := by
  have right (p : i × o) :
      (A * inputLift (o := o) T) p y = ∑ q : i, A p (q,y.2) * T q y.1 := by
    rw [Matrix.mul_apply]
    change (∑ q : i × o, A p q * (T q.1 y.1 * (1 : Matrix o o ℂ) q.2 y.2)) = _
    simp only [Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have left (p : i × o) :
      (inputLift (o := o) T)ᴴ x p = if p.2 = x.2 then star (T p.1 x.1) else 0 := by
    change star (T p.1 x.1 * (1 : Matrix o o ℂ) p.2 x.2) = _
    by_cases h : p.2 = x.2 <;> simp [Matrix.one_apply, h]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [right, left, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum, mul_assoc]

private theorem pt_pull {i k o : Type*} [Fintype i] [Fintype o] [DecidableEq o]
    (T : Matrix i k ℂ) (A : Matrix (i × o) (i × o) ℂ) :
    inputPartialTranspose ((inputLift T)ᴴ * A * inputLift T) =
      (inputLift (T.map star))ᴴ * inputPartialTranspose A * inputLift (T.map star) := by
  apply Matrix.ext
  intro x y
  change ((inputLift (o := o) T)ᴴ * A * inputLift (o := o) T) (y.1,x.2) (x.1,y.2) =
    ((inputLift (o := o) (T.map star))ᴴ * inputPartialTranspose A *
      inputLift (o := o) (T.map star)) x y
  rw [pull_entry, pull_entry, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  change star (T q y.1) * A (q,x.2) (p,y.2) * T p x.1 =
    star (star (T p x.1)) * A (q,x.2) (p,y.2) * star (T q y.1)
  rw [star_star]
  ring

private theorem joint_mul {i j k l m n a b : Type*} [Fintype k] [Fintype l]
    [Fintype a] [Fintype b] (A : Matrix (i × a) (k × a) ℂ) (B : Matrix (j × b) (l × b) ℂ)
    (C : Matrix (k × a) (m × a) ℂ) (D : Matrix (l × b) (n × b) ℂ) :
    jointChoi A B * jointChoi C D = jointChoi (A * C) (B * D) := by
  unfold jointChoi
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

private theorem joint_adjoint {i j k l a b : Type*}
    (A : Matrix (i × a) (k × a) ℂ) (B : Matrix (j × b) (l × b) ℂ) :
    (jointChoi A B)ᴴ = jointChoi Aᴴ Bᴴ := by
  unfold jointChoi
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

private theorem joint_input_lift {i j k l a b : Type*} [DecidableEq a] [DecidableEq b]
    (T : Matrix i k ℂ) (U : Matrix j l ℂ) :
    (inputLift (T ⊗ₖ U) : Matrix ((i × j) × (a × b)) ((k × l) × (a × b)) ℂ) =
      jointChoi (inputLift T) (inputLift U) := by
  apply Matrix.ext
  intro x y
  change (T x.1.1 y.1.1 * U x.1.2 y.1.2) * (1 : Matrix (a × b) (a × b) ℂ) x.2 y.2 =
    (T x.1.1 y.1.1 * (1 : Matrix a a ℂ) x.2.1 y.2.1) *
      (U x.1.2 y.1.2 * (1 : Matrix b b ℂ) x.2.2 y.2.2)
  by_cases h1 : x.2.1 = y.2.1 <;> by_cases h2 : x.2.2 = y.2.2 <;>
    simp [Matrix.one_apply, Prod.ext_iff, h1, h2]

private theorem source_pull {i k o : Type*} [Fintype k] [Fintype o] [DecidableEq o]
    (T : Matrix i k ℂ) (s : k → ℂ) :
    inputLift T * (sourceLift s : Matrix (k × o) o ℂ) = sourceLift (T *ᵥ s) := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.mul_apply, inputLift, sourceLift, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct]
  by_cases h : x.2 = y <;> simp [Matrix.one_apply, h]

private theorem contract_entry {i o : Type*} [Fintype i] [Fintype o] [DecidableEq o]
    (s : i → ℂ) (A : Matrix (i × o) (i × o) ℂ) (x y : o) :
    ((sourceLift (o := o) s)ᴴ * A * sourceLift (o := o) s) x y =
      ∑ p : i, ∑ q : i, star (s p) * A (p,x) (q,y) * s q := by
  have right (p : i × o) : (A * sourceLift (o := o) s) p y = ∑ q : i, A p (q,y) * s q := by
    simp only [Matrix.mul_apply, sourceLift, Fintype.sum_prod_type, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have left (p : i × o) :
      (sourceLift (o := o) s)ᴴ x p = if p.2 = x then star (s p.1) else 0 := by
    change star (s p.1 * (1 : Matrix o o ℂ) p.2 x) = _
    by_cases h : p.2 = x <;> simp [Matrix.one_apply, h]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [right, left, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum, mul_assoc]

private theorem psd_of_pt_form {i o : Type*} [Fintype i] [Fintype o]
    (L : Matrix (i × o) (i × o) ℂ) (hL : L.IsHermitian)
    (h : ∀ v, 0 ≤ (pairedForm (inputPartialTranspose L) v v).re) :
    (inputPartialTranspose L).PosSemidef := by
  let T := inputPartialTranspose L
  have hT : Tᴴ = T := by
    apply Matrix.ext
    intro x y
    exact congrFun (congrFun hL.eq (y.1,x.2)) (x.1,y.2)
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨hT, fun z => Complex.nonneg_iff.mpr ⟨h z, ?_⟩⟩
  have he : star (pairedForm T z z) = pairedForm T z z := by
    rw [pairedForm, ← star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hT]
  have him := congrArg Complex.im he
  rw [Complex.star_def, Complex.conj_im] at him
  exact (neg_eq_self.mp him).symm

private noncomputable def epsilon : Fin 2 × Fin 2 → ℂ :=
  fun x => if x = (0,1) then 1 else if x = (1,0) then -1 else 0

private theorem nonneg_form {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (h : A.PosSemidef) (v : n → ℂ) : 0 ≤ (pairedForm A v v).re :=
  (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1

private theorem finite_psd_kronecker {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℂ} {B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  classical
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let V : Matrix m m ℂ := hB.isHermitian.eigenvectorUnitary
  let a : n → ℂ := RCLike.ofReal ∘ hA.isHermitian.eigenvalues
  let b : m → ℂ := RCLike.ofReal ∘ hB.isHermitian.eigenvalues
  have hA' : A = U * diagonal a * Uᴴ := by
    simpa only [U, a, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose]
      using hA.isHermitian.spectral_theorem
  have hB' : B = V * diagonal b * Vᴴ := by
    simpa only [V, b, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose]
      using hB.isHermitian.spectral_theorem
  have hd : (diagonal fun x : n × m => a x.1 * b x.2).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun x => mul_nonneg
      (RCLike.ofReal_nonneg.mpr (hA.eigenvalues_nonneg x.1))
      (RCLike.ofReal_nonneg.mpr (hB.eigenvalues_nonneg x.2))
  rw [hA', hB', Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
    ← Matrix.conjTranspose_kronecker, Matrix.diagonal_kronecker_diagonal]
  exact hd.mul_mul_conjTranspose_same _

private theorem rank_two_output {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (L : Matrix (Fin 2 × a) (Fin 2 × a) ℂ) (M : Matrix (Fin 2 × b) (Fin 2 × b) ℂ)
    (P : Matrix ((Fin 2 × Fin 2) × (a × b)) ((Fin 2 × Fin 2) × (a × b)) ℂ)
    (hL : L.PosSemidef) (hM : M.PosSemidef) (hP : P.PosSemidef)
    (hW : P * sourceLift (o := a × b) epsilon = 0)
    (hQ : (inputPartialTranspose (jointChoi L M - P)).PosSemidef) :
    (outputPartialTranspose ((sourceLift epsilon)ᴴ * jointChoi L M * sourceLift epsilon)).PosSemidef := by
  have hsource : sourceLift (o := a × b) epsilon = antisymmetricSource := by
    apply Matrix.ext
    intro x y
    by_cases h : x.2 = y <;> simp [sourceLift, antisymmetricSource, epsilon, Matrix.one_apply, h]
  have hs : P * antisymmetricSource (o := a × b) = 0 := by
    rw [← hsource]
    exact hW
  have hTensor : localTensor L M = jointChoi L M :=
    Matrix.ext fun _ _ => rfl
  have hQ' : (inputPartialTranspose (localTensor L M - P)).PosSemidef := hTensor.symm ▸ hQ
  have hQform (v : TwoInputs (a × b) → ℂ) :
      0 ≤ (pairedForm (inputPartialTranspose (localTensor L M - P)) v v).re := nonneg_form hQ' v
  obtain hLeft | hRight := @two_input_certificate_local_transpose_nonnegative a b _ _ L M
    hL.isHermitian.eq (nonneg_form hL) (nonneg_form hM) P hP.isHermitian.eq
    (nonneg_form hP) hs hQform
  · have h : (inputPartialTranspose L).PosSemidef := psd_of_pt_form L hL.isHermitian hLeft
    have he : (outputPartialTranspose ((sourceLift epsilon)ᴴ * jointChoi L M * sourceLift epsilon))ᵀ =
        (sourceLift epsilon)ᴴ * jointChoi (inputPartialTranspose L)ᵀ M * sourceLift epsilon := by
      apply Matrix.ext
      intro x y
      change ((sourceLift (o := a × b) epsilon)ᴴ * jointChoi L M *
        sourceLift (o := a × b) epsilon) (y.1,x.2) (x.1,y.2) = _
      rw [contract_entry, contract_entry]
      rfl
    have hp := ((finite_psd_kronecker h.transpose hM).submatrix regroup).conjTranspose_mul_mul_same (sourceLift epsilon)
    have hp' : (outputPartialTranspose
        ((sourceLift epsilon)ᴴ * jointChoi L M * sourceLift epsilon))ᵀ.PosSemidef := by
      rw [he]
      exact hp
    simpa only [Matrix.transpose_transpose] using hp'.transpose
  · have h : (inputPartialTranspose M).PosSemidef := psd_of_pt_form M hM.isHermitian hRight
    have he : outputPartialTranspose ((sourceLift epsilon)ᴴ * jointChoi L M * sourceLift epsilon) =
        (sourceLift epsilon)ᴴ * jointChoi L (inputPartialTranspose M)ᵀ * sourceLift epsilon := by
      apply Matrix.ext
      intro x y
      change ((sourceLift (o := a × b) epsilon)ᴴ * jointChoi L M *
        sourceLift (o := a × b) epsilon) (x.1,y.2) (y.1,x.2) = _
      rw [contract_entry, contract_entry]
      rfl
    rw [he]
    exact ((finite_psd_kronecker hL h.transpose).submatrix regroup).conjTranspose_mul_mul_same _

/-- A pure source is of Schmidt rank at most two if it is a sum of two product vectors. -/
def SchmidtRankAtMostTwo {i j : Type*} (s : i × j → ℂ) : Prop :=
  ∃ (u₀ u₁ : i → ℂ) (v₀ v₁ : j → ℂ), ∀ x, s x = u₀ x.1 * v₀ x.2 + u₁ x.1 * v₁ x.2

private theorem epsilon_coordinates {i j : Type*} {s : i × j → ℂ}
    (h : SchmidtRankAtMostTwo s) :
    ∃ (T : Matrix i (Fin 2) ℂ) (U : Matrix j (Fin 2) ℂ), (T ⊗ₖ U) *ᵥ epsilon = s := by
  obtain ⟨u₀,u₁,v₀,v₁,hs⟩ := h
  let T : Matrix i (Fin 2) ℂ := fun x k => if k = 0 then u₀ x else u₁ x
  let U : Matrix j (Fin 2) ℂ := fun y k => if k = 0 then -v₁ y else v₀ y
  refine ⟨T,U,?_⟩
  funext x
  rw [hs]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, epsilon, T, U, Prod.ext_iff]
  change u₀ x.1 * v₀ x.2 + -(u₁ x.1 * -v₁ x.2) = _
  ring

/-- For every finite output dimension, the certificate forces a pure rank-at-most-two
    source to have positive partial transpose. -/
theorem schmidt_rank2_source_ppt [DecidableEq a] [DecidableEq b]
    (L : Matrix (i × a) (i × a) ℂ) (M : Matrix (j × b) (j × b) ℂ)
    (P : Matrix ((i × j) × (a × b)) ((i × j) × (a × b)) ℂ) (s : i × j → ℂ)
    (hs : SchmidtRankAtMostTwo s) (hL : L.PosSemidef) (hM : M.PosSemidef) (hP : P.PosSemidef)
    (hW : P * sourceLift (o := a × b) s = 0)
    (hQ : (inputPartialTranspose (jointChoi L M - P)).PosSemidef) :
    (outputPartialTranspose ((sourceLift s)ᴴ * jointChoi L M * sourceLift s)).PosSemidef := by
  obtain ⟨T,U,hTU⟩ := epsilon_coordinates hs
  let K : Matrix ((i × j) × (a × b)) ((Fin 2 × Fin 2) × (a × b)) ℂ := inputLift (T ⊗ₖ U)
  let L' := (inputLift (o := a) T)ᴴ * L * inputLift (o := a) T
  let M' := (inputLift (o := b) U)ᴴ * M * inputLift (o := b) U
  let P' := Kᴴ * P * K
  have hJ : Kᴴ * jointChoi L M * K = jointChoi L' M' := by
    dsimp only [K, L', M']
    rw [joint_input_lift, joint_adjoint, joint_mul, joint_mul]
  have hSource : K * sourceLift (o := a × b) epsilon = sourceLift (o := a × b) s := by
    dsimp only [K]
    rw [source_pull, hTU]
  have hW' : P' * sourceLift (o := a × b) epsilon = 0 := by
    dsimp only [P']
    rw [Matrix.mul_assoc, hSource, Matrix.mul_assoc, hW, Matrix.mul_zero]
  have hQ' : (inputPartialTranspose (jointChoi L' M' - P')).PosSemidef := by
    rw [← hJ, show P' = Kᴴ * P * K from rfl, ← Matrix.sub_mul, ← Matrix.mul_sub]
    dsimp only [K]
    rw [pt_pull]
    exact hQ.conjTranspose_mul_mul_same _
  have hOutput : (sourceLift (o := a × b) s)ᴴ * jointChoi L M * sourceLift (o := a × b) s =
      (sourceLift (o := a × b) epsilon)ᴴ * jointChoi L' M' * sourceLift (o := a × b) epsilon := by
    rw [← hSource, ← hJ, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hOutput]
  exact rank_two_output L' M' P' (hL.conjTranspose_mul_mul_same _) (hM.conjTranspose_mul_mul_same _)
    (hP.conjTranspose_mul_mul_same _) hW' hQ'

#print axioms schmidt_rank2_source_ppt

end WernerStage20
