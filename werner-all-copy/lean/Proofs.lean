import Challenge
import Mathlib.Tactic

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

private lemma swap_entry {d : ℕ} (x y : Pair d) :
    swapMatrix d x y = if y = (x.2, x.1) then 1 else 0 := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  simp only [swapMatrix, delta, Prod.mk.injEq]
  by_cases h₁ : i = l <;> by_cases h₂ : j = k <;>
    simp_all [eq_comm, and_comm]

private lemma swap_hermitian (d : ℕ) : (swapMatrix d)ᴴ = swapMatrix d := by
  ext i j
  rw [conjTranspose_apply, swap_entry j i]
  split <;> simp [swapMatrix, delta, *]

private lemma swap_square (d : ℕ) : swapMatrix d * swapMatrix d = 1 := by
  apply Matrix.ext
  intro x y
  change (∑ z, swapMatrix d x z * swapMatrix d z y) = (1 : Square (Pair d)) x y
  calc
    _ = swapMatrix d x (y.2, y.1) := by
      have hre (z : Pair d) : swapMatrix d z y = if z = (y.2,y.1) then 1 else 0 := rfl
      simp only [hre, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    _ = _ := by simp [swapMatrix, delta, Matrix.one_apply]

theorem swap_psd (d : ℕ) : ((1 : Square (Pair d)) - swapMatrix d).PosSemidef := by
  let A : Square (Pair d) := 1 - swapMatrix d
  have hA : Aᴴ * A = A + A := by
    dsimp [A]
    rw [conjTranspose_sub, conjTranspose_one, swap_hermitian, sub_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.one_mul, mul_one, swap_square]
    abel
  have h := (posSemidef_conjTranspose_mul_self A).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h' : (1 / 2 : ℝ) • (A + A) = A := by
    rw [← two_smul ℝ A, smul_smul]
    norm_num
  rwa [hA, h'] at h

private lemma trace_swap (d : ℕ) : (swapMatrix d).trace = (d : ℂ) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  have h (i j : Fin d) : swapMatrix d (i,j) (i,j) = delta i j := by
    by_cases h : i = j <;> simp [swapMatrix, delta, Prod.mk.injEq, eq_comm, *]
  simp [h, delta]

theorem werner8_state : IsState werner8Pair := by
  refine ⟨?_, ?_⟩
  · have h : (23 : ℂ) • (1 : Square (Pair 8)) - (3 : ℂ) • swapMatrix 8 =
        (20 : ℝ) • (1 : Square (Pair 8)) + (3 : ℝ) • (1 - swapMatrix 8) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.real_smul]
      norm_num
      ring
    rw [werner8Pair, h]
    refine ((PosSemidef.one.smul (show (0 : ℝ) ≤ 20 by norm_num)).add
      ((swap_psd 8).smul (show (0 : ℝ) ≤ 3 by norm_num))).smul ?_
    exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  · norm_num [werner8Pair, trace_smul, trace_sub, trace_swap, Fintype.card_prod]

theorem werner8_npt : IsNPT werner8Pair := by
  refine ⟨maximallyCorrelated 8, ?_⟩
  have h : (transposeRight werner8Pair).mulVec (maximallyCorrelated 8) =
      (-1 / 1448 : ℂ) • maximallyCorrelated 8 := by
    funext x
    rcases x with ⟨i,j⟩
    change (∑ ab : Pair 8, werner8Pair (i,ab.2) (ab.1,j) * delta ab.1 ab.2) =
      (-1 / 1448 : ℂ) * delta i j
    simp only [Fintype.sum_prod_type, delta, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hswap (a : Fin 8) : swapMatrix 8 (i,a) (a,j) = delta i j := by
      simp [swapMatrix, delta, Prod.mk.injEq]
    have hone (a : Fin 8) : (1 : Square (Pair 8)) (i,a) (a,j) =
        if a = i ∧ i = j then 1 else 0 := by
      rw [Matrix.one_apply]
      simp only [Prod.mk.injEq]
      congr 1
      exact propext ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.symm,h₁.trans h₂⟩,
        fun ⟨h₁,h₂⟩ => ⟨h₁.symm,h₁.trans h₂⟩⟩
    simp only [werner8Pair, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, hswap, hone]
    by_cases h : i = j
    · simp only [h, delta, ite_true, and_true, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, mul_ite, mul_one, mul_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    · simp [h, delta]
  rw [h]
  have hn : (star (maximallyCorrelated 8) ⬝ᵥ ((-1 / 1448 : ℂ) • maximallyCorrelated 8)) =
      (-8 / 1448 : ℂ) := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      maximallyCorrelated]
    simp_rw [delta]
    simp only [apply_ite star, star_one, star_zero, ite_mul, zero_mul, one_mul]
    norm_num [Finset.sum_ite_eq]
  rw [hn]
  norm_num

open scoped MatrixOrder in
theorem choi_kraus {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : J.PosSemidef) :
    ∃ K : (ι × η) → Matrix η ι ℂ, ∀ X : Square ι,
      choiAction J X = ∑ z, K z * X * (K z)ᴴ := by
  classical
  have ⟨D, hD, _, hDD⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hJ.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hJ.nonneg)
  have hD' : Dᴴ = D := hD.star_eq
  have h : Dᴴ * D = J := by rw [hD', hDD]
  refine ⟨fun z a i => star (D z (i,a)), fun X => ?_⟩
  apply Matrix.ext
  intro a b
  change (∑ i, ∑ j, J (i,a) (j,b) * X i j) = _
  rw [← h]
  simp only [Matrix.sum_apply]
  change (∑ i, ∑ j, (∑ z : ι × η, star (D z (i,a)) * D z (j,b)) * X i j) =
    ∑ z : ι × η, ∑ j, (∑ i, star (D z (i,a)) * X i j) * star (star (D z (j,b)))
  simp_rw [star_star, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ z : ι × η, ∑ j, star (D z (i,a)) * D z (j,b) * X i j := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem choi_positive {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : J.PosSemidef) (X : Square ι) (hX : X.PosSemidef) :
    (choiAction J X).PosSemidef := by
  obtain ⟨K, hK⟩ := choi_kraus J hJ
  rw [hK]
  exact Matrix.posSemidef_sum _ fun z _ => hX.mul_mul_conjTranspose_same (K z)

theorem choi_completely_positive_two {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : J.PosSemidef) :
    CompletelyPositiveOnTwoBlocks (choiAction J) := by
  classical
  obtain ⟨K, hK⟩ := choi_kraus J hJ
  intro A B C D hX
  simp only [hK]
  let K₂ (z : ι × η) : Matrix (η ⊕ η) (ι ⊕ ι) ℂ := fromBlocks (K z) 0 0 (K z)
  have hsum := Matrix.posSemidef_sum (Finset.univ : Finset (ι × η))
    (fun z _ => hX.mul_mul_conjTranspose_same (K₂ z))
  simp only [K₂, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply] at hsum
  convert hsum using 1
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply]

private theorem choi_transpose {ι η : Type*} [Fintype ι]
    (J : Square (ι × η)) (X : Square ι) :
    choiAction J Xᵀ = choiAction (transposeInput J) X := by
  apply Matrix.ext
  intro a b
  change (∑ i, ∑ j, J (i,a) (j,b) * X j i) = ∑ i, ∑ j, J (j,a) (i,b) * X i j
  rw [Finset.sum_comm]

theorem choi_completely_copositive_two {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : (transposeInput J).PosSemidef) :
    CompletelyCopositiveOnTwoBlocks (choiAction J) := by
  intro A B C D hX
  simp only [choi_transpose]
  exact choi_completely_positive_two (transposeInput J) hJ A B C D hX

theorem choi_difference {ι η : Type*} [Fintype ι]
    (J Q : Square (ι × η)) (X : Square ι) :
    choiAction (J - Q) X = choiAction J X - choiAction Q X := by
  apply Matrix.ext
  intro a b
  change (∑ i, ∑ j, (J (i,a) (j,b) - Q (i,a) (j,b)) * X i j) =
    (∑ i, ∑ j, J (i,a) (j,b) * X i j) - (∑ i, ∑ j, Q (i,a) (j,b) * X i j)
  simp only [sub_mul, Finset.sum_sub_distrib]

theorem choi_apply_adjoint {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : J.PosSemidef) (X : Square ι) :
    choiAction J Xᴴ = (choiAction J X)ᴴ := by
  obtain ⟨K,hK⟩ := choi_kraus J hJ
  rw [hK, hK]
  have h := map_sum (Matrix.conjTransposeAddEquiv η η ℂ)
    (fun z => K z * X * (K z)ᴴ) Finset.univ
  change (∑ z, K z * Xᴴ * (K z)ᴴ) =
    Matrix.conjTransposeAddEquiv η η ℂ (∑ z, K z * X * (K z)ᴴ)
  rw [h]
  change (∑ z, K z * Xᴴ * (K z)ᴴ) = ∑ z, (K z * X * (K z)ᴴ)ᴴ
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem outer_adjoint {ι : Type*} (u v : ι → ℂ) : (outer u v)ᴴ = outer v u := by
  apply Matrix.ext
  intro i j
  change star (u j * star (v i)) = v i * star (u j)
  simp [mul_comm]

theorem choi_outer_right_kernel {ι η : Type*} [Fintype ι]
    (J : Square (ι × η)) (u : ι → ℂ)
    (hk : ∀ i a b, ∑ j, J (i,a) (j,b) * star (u j) = 0) (v : ι → ℂ) :
    choiAction J (outer v u) = 0 := by
  apply Matrix.ext
  intro a b
  change (∑ i, ∑ j, J (i,a) (j,b) * (v i * star (u j))) = 0
  have := fun i j => mul_left_comm (J (i,a) (j,b)) (v i) (star (u j))
  simp only [this, ← Finset.mul_sum, hk, mul_zero, Finset.sum_const_zero]

private theorem signed_tensor {ι η : Type*} [Fintype ι] [Fintype η]
    (J Q : Square ι) (K R : Square η)
    (hjp : (J + Q).PosSemidef) (hjm : (J - Q).PosSemidef)
    (hkp : (K + R).PosSemidef) (hkm : (K - R).PosSemidef) :
    (J ⊗ₖ K + Q ⊗ₖ R).PosSemidef ∧ (J ⊗ₖ K - Q ⊗ₖ R).PosSemidef := by
  have hp : J ⊗ₖ K + Q ⊗ₖ R =
      (1 / 2 : ℝ) • ((J + Q) ⊗ₖ (K + R) + (J - Q) ⊗ₖ (K - R)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Algebra.smul_def]
    ring
  have hm : J ⊗ₖ K - Q ⊗ₖ R =
      (1 / 2 : ℝ) • ((J - Q) ⊗ₖ (K + R) + (J + Q) ⊗ₖ (K - R)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Algebra.smul_def]
    ring
  rw [hp, hm]
  exact ⟨((hjp.kronecker hkp).add (hjm.kronecker hkm)).smul (by norm_num),
    ((hjm.kronecker hkp).add (hjp.kronecker hkm)).smul (by norm_num)⟩

theorem all_copies_choi_sandwich {ι : Type} [Fintype ι] (J Q : Square ι)
    (hjp : (J + Q).PosSemidef) (hjm : (J - Q).PosSemidef) (n : ℕ) :
    (tensorPower J n + tensorPower Q n).PosSemidef ∧
    (tensorPower J n - tensorPower Q n).PosSemidef := by
  have finitePower : ∀ n, Fintype (PowerIndex ι n) := by
    intro t
    induction t with
    | zero => exact inferInstanceAs (Fintype Unit)
    | succ t ih =>
      letI : Fintype (PowerIndex ι t) := ih
      exact inferInstanceAs (Fintype (ι × PowerIndex ι t))
  induction n with
  | zero =>
    change ((1 : Square Unit) + 1).PosSemidef ∧ ((1 : Square Unit) - 1).PosSemidef
    exact ⟨PosSemidef.one.add PosSemidef.one, by simp [PosSemidef.zero]⟩
  | succ n ih =>
    let : Fintype (PowerIndex ι n) := finitePower n
    exact signed_tensor J Q (tensorPower J n) (tensorPower Q n) hjp hjm ih.1 ih.2

theorem restricted_block_psd {ι η : Type*} [Fintype η]
    (C S : Square ι →ₗ[ℂ] Square η) (u v : ι → ℂ)
    (hco : CompletelyCopositiveOnTwoBlocks S)
    (huu : S (outer u u) = C (outer u u))
    (hvu : S (outer v u) = C (outer v u))
    (huv : S (outer u v) = C (outer u v))
    (hvv : (C (outer v v) - S (outer v v)).PosSemidef) :
    (fromBlocks (C (outer (u - v) (u - v))) (C (outer v (u - v)))
      (C (outer (u - v) v)) (C (outer v v))).PosSemidef := by
  classical
  let p : ι ⊕ ι → ℂ := Sum.elim u v
  have hGram : (fromBlocks (outer u u) (outer u v) (outer v u) (outer v v)).PosSemidef := by
    convert posSemidef_vecMulVec_self_star p using 1
    ext (i | i) (j | j) <;> rfl
  have hS := hco (outer u u)ᵀ (outer v u)ᵀ (outer u v)ᵀ (outer v v)ᵀ
    (by simpa only [Matrix.fromBlocks_transpose] using hGram.transpose)
  simp only [Matrix.transpose_transpose, huu, hvu, huv] at hS
  let V : Matrix (η ⊕ η) η ℂ :=
    Matrix.of fun i j => Sum.elim (fun _ => 0) (fun a => (1 : Square η) a j) i
  have hD : (fromBlocks (0 : Square η) 0 0 (C (outer v v) - S (outer v v))).PosSemidef := by
    convert hvv.mul_mul_conjTranspose_same V using 1
    ext (i | i) (j | j) <;> simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
      simp [V, Matrix.one_apply, eq_comm]
  have hC := hS.add hD
  have cancel : S (outer v v) + (C (outer v v) - S (outer v v)) = C (outer v v) := by abel
  simp only [fromBlocks_add, add_zero, cancel] at hC
  let E : Square (η ⊕ η) := fromBlocks (1 : Square η) (-1) 0 1
  convert hC.mul_mul_conjTranspose_same E using 1
  have outSubL (a b c : ι → ℂ) : outer (a - b) c = outer a c - outer b c := by
    ext i j
    simp [outer, vecMulVec, sub_mul]
  have outSubR (a b c : ι → ℂ) : outer a (b - c) = outer a b - outer a c := by
    ext i j
    simp [outer, vecMulVec, mul_sub]
  simp only [E, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, conjTranspose_neg,
    fromBlocks_multiply, one_mul, neg_mul, mul_neg, mul_one, zero_mul, mul_zero, zero_add,
    outSubL, outSubR, map_sub]
  congr 1

theorem restricted_block_from_choi {ι η : Type*} [Fintype ι] [Fintype η]
    (J Q : Square (ι × η)) (u v : ι → ℂ)
    (hD : (J - Q).PosSemidef)
    (hQ : (transposeInput Q).PosSemidef)
    (hk : ∀ i a b, ∑ j, (J - Q) (i,a) (j,b) * star (u j) = 0) :
    let C := choiAction J
    (fromBlocks (C (outer (u - v) (u - v))) (C (outer v (u - v)))
      (C (outer (u - v) v)) (C (outer v v))).PosSemidef := by
  have hR (x : ι → ℂ) := choi_outer_right_kernel (J-Q) u hk x
  have hL : choiAction (J-Q) (outer u v) = 0 := by
    rw [← outer_adjoint v u, choi_apply_adjoint _ hD, hR v, conjTranspose_zero]
  apply restricted_block_psd (choiAction J) (choiAction Q) u v
    (choi_completely_copositive_two Q hQ)
  · exact (sub_eq_zero.mp ((choi_difference J Q _).symm.trans (hR u))).symm
  · exact (sub_eq_zero.mp ((choi_difference J Q _).symm.trans (hR v))).symm
  · exact (sub_eq_zero.mp ((choi_difference J Q _).symm.trans hL)).symm
  · rw [← choi_difference]
    exact choi_positive (J-Q) hD _ (posSemidef_vecMulVec_self_star v)


end WernerStage7

