module

public import FiniteChoi22
public import ScalarCoherence22
public import SoftEffectSplit22
import Mathlib.Tactic.Ring

public section

namespace WernerStage7
end WernerStage7

namespace WernerStage13
end WernerStage13

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage22

open WernerStage7 (Square choiAction outer sesq pullEffect pullEffect_sesq pullEffect_psd
  pullEffect_pd tensor_effect_complements local_filter_quadratic)
open WernerStage13 (rectangularProductChoi)

set_option allowUnsafeReducibility true in
attribute [local reducible] WernerStage7.Square

set_option backward.isDefEq.respectTransparency false

@[expose] def productKet {ν ξ : Type*} (x : ν → ℂ) (y : ξ → ℂ) : ν × ξ → ℂ :=
  fun a => x a.1 * y a.2

theorem rectangular_product_posSemidef {ι η ν ξ : Type*}
    [Fintype ι] [Fintype η] [Fintype ν] [Fintype ξ]
    {L : Square (ι × ν)} {M : Square (η × ξ)}
    (hL : L.PosSemidef) (hM : M.PosSemidef) : (rectangularProductChoi L M).PosSemidef :=
  (finite_kronecker_posSemidef hL hM).submatrix
    (fun p : (ι × η) × (ν × ξ) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))

private theorem pullEffect_product {ι η ν ξ : Type*} [Fintype ν] [Fintype ξ]
    (L : Square (ι × ν)) (M : Square (η × ξ)) (x : ν → ℂ) (y : ξ → ℂ) :
    pullEffect (rectangularProductChoi L M) (productKet x y) = pullEffect L x ⊗ₖ pullEffect M y := by
  apply Matrix.ext
  intro p q
  let f (a b : ν) (c d : ξ) :=
    (star (x a) * L (q.1,a) (p.1,b) * x b) * (star (y c) * M (q.2,c) (p.2,d) * y d)
  have h (a b : ν × ξ) :
      star (productKet x y a) * rectangularProductChoi L M (q,a) (p,b) * productKet x y b =
        f a.1 b.1 a.2 b.2 := by
    simp only [productKet, rectangularProductChoi, f, star_mul]
    ring
  change (∑ a, ∑ b, star (productKet x y a) * rectangularProductChoi L M (q,a) (p,b) *
    productKet x y b) = _
  simp only [h, Fintype.sum_prod_type]
  change (∑ a, ∑ c, ∑ b, ∑ d, f a b c d) =
    (∑ a, ∑ b, star (x a) * L (q.1,a) (p.1,b) * x b) *
    (∑ c, ∑ d, star (y c) * M (q.2,c) (p.2,d) * y d)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

private theorem rank_one_dominance {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq η]
    (X E T : Square ι) (F : Square η) (h : (X-Tᴴ*E*T).PosSemidef) (hF : F.PosSemidef)
    (u : ι × η → ℂ) :
    let v := (T ⊗ₖ (1 : Square η)).mulVec u
    (sesq (E ⊗ₖ F) v v).re ≤ (sesq (X ⊗ₖ F) u u).re := by
  let Z := T ⊗ₖ (1 : Square η)
  have heq : Zᴴ * (E ⊗ₖ F) * Z = (Tᴴ * E * T) ⊗ₖ F := by
    dsimp [Z]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have hp : (X ⊗ₖ F - Zᴴ * (E ⊗ₖ F) * Z).PosSemidef := by
    rw [heq]
    convert finite_kronecker_posSemidef h hF using 1
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [sub_mul]
  have hquad : star u ⬝ᵥ ((Zᴴ * (E ⊗ₖ F) * Z).mulVec u) =
      star (Z.mulVec u) ⬝ᵥ ((E ⊗ₖ F).mulVec (Z.mulVec u)) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using local_filter_quadratic (E ⊗ₖ F) Zᴴ u
  have hu := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg u)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hquad] at hu
  exact sub_nonneg.mp hu

theorem rectangular_weak_rank_one {ι η ν ξ : Type*}
    [Fintype ι] [Fintype η] [Fintype ν] [Fintype ξ]
    (L : Square (ι × ν)) (M : Square (η × ξ)) (hL : L.PosDef) (hM : M.PosSemidef)
    (u : ι × η → ℂ) (x₀ x₁ : ν → ℂ) (y₀ y₁ : ξ → ℂ)
    (hR : ∀ v : ι × η → ℂ, let w := u - v; let T := choiAction (rectangularProductChoi L M)
      (fromBlocks (T (outer w w)) (T (outer v w))
        (T (outer w v)) (T (outer v v))).PosSemidef) :
    let R := choiAction (rectangularProductChoi L M) (outer u u)
    let pop (x : ν → ℂ) (y : ξ → ℂ) := (sesq R (productKet x y) (productKet x y)).re
    ‖sesq R (productKet x₀ y₀) (productKet x₁ y₁)‖ ≤
      Real.sqrt (pop x₀ y₀ * pop x₀ y₁) + Real.sqrt (pop x₁ y₀ * pop x₁ y₁) +
        2 * Real.sqrt (pop x₀ y₁ * pop x₁ y₀) := by
  classical
  let J := rectangularProductChoi L M
  let T := choiAction J
  let R := T (outer u u)
  let pop (x : ν → ℂ) (y : ξ → ℂ) := (sesq R (productKet x y) (productKet x y)).re
  change ‖sesq R (productKet x₀ y₀) (productKet x₁ y₁)‖ ≤
    Real.sqrt (pop x₀ y₀ * pop x₀ y₁) + Real.sqrt (pop x₁ y₀ * pop x₁ y₁) +
      2 * Real.sqrt (pop x₀ y₁ * pop x₁ y₀)
  by_cases hn : x₀ ≠ 0 ∨ x₁ ≠ 0
  · let E₀ := pullEffect L x₀
    let E₁ := pullEffect L x₁
    let F₀ := pullEffect M y₀
    let F₁ := pullEffect M y₁
    have he₀ := pullEffect_psd L hL.posSemidef x₀
    have he₁ := pullEffect_psd L hL.posSemidef x₁
    have hf₀ := pullEffect_psd M hM y₀
    have hf₁ := pullEffect_psd M hM y₁
    have hE : (E₀ + E₁).PosDef := by
      rcases hn with h | h
      · exact (pullEffect_pd L hL x₀ h).add_posSemidef he₁
      · rw [add_comm]
        exact (pullEffect_pd L hL x₁ h).add_posSemidef he₀
    obtain ⟨A,B,hab,h00,_,_,h11,h01,h10⟩ := soft_effect_split E₀ E₁ he₀ he₁ hE
    let v := (A ⊗ₖ (1 : Square η)).mulVec u
    let w := (B ⊗ₖ (1 : Square η)).mulVec u
    have hw : u-v = w := by
      have hsum : v+w = u := tensor_effect_complements A B hab u
      rw [← hsum, add_comm, add_sub_cancel_right]
    have energy (x : ν → ℂ) (y : ξ → ℂ) (z : ι × η → ℂ) :
        (sesq (T (outer z z)) (productKet x y) (productKet x y)).re =
          (sesq (pullEffect L x ⊗ₖ pullEffect M y) z z).re := by
      change (sesq (choiAction J (outer z z)) (productKet x y) (productKet x y)).re = _
      rw [pullEffect_sesq, pullEffect_product]
    have hJ : J.PosSemidef := rectangular_product_posSemidef hL.posSemidef hM
    have hPos : R.PosSemidef := choi_positive J hJ _ (posSemidef_vecMulVec_self_star u)
    have hp (x : ν → ℂ) (y : ξ → ℂ) : 0 ≤ pop x y :=
      (Complex.nonneg_iff.mp (hPos.dotProduct_mulVec_nonneg (productKet x y))).1
    apply weak_coherence_of_split T (choi_completely_positive_two J hJ) u v
      (productKet x₀ y₀) (productKet x₁ y₁) (pop x₀ y₀) (pop x₀ y₁) (pop x₁ y₀) (pop x₁ y₁)
      (hp x₀ y₀) (hp x₁ y₀) (hR v)
    all_goals dsimp only [pop, R]
    · rw [energy, energy]
      exact rank_one_dominance E₀ E₀ A F₀ h00 hf₀ u
    · rw [energy, energy]
      exact rank_one_dominance E₀ E₁ A F₁ h01 hf₁ u
    · rw [hw, energy, energy]
      exact rank_one_dominance E₁ E₀ B F₀ h10 hf₀ u
    · rw [hw, energy, energy]
      exact rank_one_dominance E₁ E₁ B F₁ h11 hf₁ u
  · have hx₀ : x₀ = 0 := by
      by_contra h
      exact hn (.inl h)
    have hx₁ : x₁ = 0 := by
      by_contra h
      exact hn (.inr h)
    have hz (y : ξ → ℂ) : productKet (0 : ν → ℂ) y = 0 := by
      funext j
      exact zero_mul (y j.2)
    simp [hx₀, hx₁, pop, hz, sesq]

end WernerStage22
