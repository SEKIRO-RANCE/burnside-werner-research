import BlockCoherence

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

def pullEffect {ι η : Type*} [Fintype η] (J : Square (ι × η)) (x : η → ℂ) : Square ι :=
  fun j i => ∑ a, ∑ b, star (x a) * J (i,a) (j,b) * x b

private def embedKet {ι η : Type*} [DecidableEq ι] (x : η → ℂ) : Matrix (ι × η) ι ℂ :=
  fun a i => delta a.1 i * x a.2

private theorem pullEffect_eq {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι]
    (J : Square (ι × η)) (x : η → ℂ) :
    pullEffect J x = ((embedKet x)ᴴ * J * embedKet x)ᵀ := by
  apply Matrix.ext
  intro j i
  change (∑ a, ∑ b, star (x a) * J (i,a) (j,b) * x b) =
    ∑ q : ι × η, (∑ p : ι × η, star (embedKet x p i) * J p q) * embedKet x q j
  have h1 (q : ι × η) :
      (∑ p : ι × η, star (embedKet x p i) * J p q) = ∑ a, star (x a) * J (i,a) q := by
    simp only [Fintype.sum_prod_type, embedKet, delta, ite_mul, one_mul, zero_mul,
      apply_ite star, star_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp_rw [h1]
  rw [Fintype.sum_prod_type]
  simp only [embedKet, delta, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

theorem pullEffect_psd {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : J.PosSemidef) (x : η → ℂ) :
    (pullEffect J x).PosSemidef := by
  classical
  rw [pullEffect_eq]
  exact (hJ.conjTranspose_mul_mul_same _).transpose

theorem pullEffect_pd {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : J.PosDef) (x : η → ℂ) (hx : x ≠ 0) :
    (pullEffect J x).PosDef := by
  classical
  rw [pullEffect_eq, Matrix.PosDef.transpose_iff]
  apply hJ.conjTranspose_mul_mul_same
  intro a b h
  obtain ⟨y,hy⟩ : ∃ y, x y ≠ 0 := by
    by_contra! hh
    exact hx (funext hh)
  funext i
  have hEval (v : ι → ℂ) : (embedKet x).mulVec v (i,y) = x y * v i := by
    change (∑ j, (delta i j * x y) * v j) = _
    simp [delta, ite_mul]
  have h' := congrFun h (i,y)
  rw [hEval, hEval] at h'
  exact mul_left_cancel₀ hy h'

theorem pullEffect_sesq {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (v w : ι → ℂ) (x : η → ℂ) :
    sesq (choiAction J (outer v w)) x x = sesq (pullEffect J x) w v := by
  change (∑ a, star (x a) * (∑ b, (∑ i, ∑ j, J (i,a) (j,b) * (v i * star (w j))) * x b)) =
    ∑ j, star (w j) * (∑ i, (∑ a, ∑ b, star (x a) * J (i,a) (j,b) * x b) * v i)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  let f (a b : η) (i j : ι) := star (x a) * (J (i,a) (j,b) * (v i * star (w j)) * x b)
  change (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = _
  calc
    _ = ∑ ab : η × η, ∑ ij : ι × ι, f ab.1 ab.2 ij.1 ij.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ ij : ι × ι, ∑ ab : η × η, f ab.1 ab.2 ij.1 ij.2 := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ a, ∑ b, f a b i j := by
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [f]
      ring

end WernerStage7
