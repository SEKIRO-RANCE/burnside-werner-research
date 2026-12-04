module

public import RectangularScalarWeak22
public import SignedTensor22
import Mathlib.Tactic.Ring

public section

namespace WernerStage7
end WernerStage7

namespace WernerStage8
end WernerStage8

namespace WernerStage13
end WernerStage13

open Matrix WernerStage8
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage22

open WernerStage7 (PowerIndex choiShuffle tensorPower jointTensor tensorVector wordPower
  choiAction outer sesq transposeInput jointTensor_succ jointTensor_action_outer
  jointTensor_transpose jointTensor_kernel)
open WernerStage13 (rectangularProductChoi)

attribute [local instance] WernerStage7.powerIndexFintype

set_option allowUnsafeReducibility true in
attribute [local reducible] WernerStage7.Square WernerStage8.Square WernerStage8.Pair

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private def regroup {α β γ δ : Type*} (f : α → β) (g : γ → δ) :
    α × γ → β × δ := fun p => (f p.1,g p.2)

private theorem rectangular_joint_product {ι η ν ξ : Type}
    (L : Square (ι × ν)) (M : Square (η × ξ)) (n : ℕ) :
    (jointTensor (rectangularProductChoi L M) n).submatrix
      (regroup (choiShuffle n) (choiShuffle n)) (regroup (choiShuffle n) (choiShuffle n)) =
      rectangularProductChoi (jointTensor L n) (jointTensor M n) := by
  induction n with
  | zero =>
    ext ⟨⟨⟨⟩,⟨⟩⟩,⟨⟨⟩,⟨⟩⟩⟩ ⟨⟨⟨⟩,⟨⟩⟩,⟨⟨⟩,⟨⟩⟩⟩
    change (1 : ℂ) = 1 * 1
    simp
  | succ n ih =>
    ext ⟨⟨⟨a,atl⟩,⟨b,bt⟩⟩,⟨⟨c,ct⟩,⟨d,dt⟩⟩⟩ ⟨⟨⟨e,et⟩,⟨f,ft⟩⟩,⟨⟨g,gt⟩,⟨h,ht⟩⟩⟩
    let s := choiShuffle n (ι := ι) (η := η)
    let t := choiShuffle n (ι := ν) (η := ξ)
    have hh := congrFun (congrFun ih ((atl,bt),(ct,dt))) ((et,ft),(gt,ht))
    change jointTensor (rectangularProductChoi L M) n (s (atl,bt),t (ct,dt)) (s (et,ft),t (gt,ht)) =
      jointTensor L n (atl,ct) (et,gt) * jointTensor M n (bt,dt) (ft,ht) at hh
    change jointTensor (rectangularProductChoi L M) (n+1) (((a,b),s (atl,bt)),((c,d),t (ct,dt)))
      (((e,f),s (et,ft)),((g,h),t (gt,ht))) =
        jointTensor L (n+1) ((a,atl),(c,ct)) ((e,et),(g,gt)) *
          jointTensor M (n+1) ((b,bt),(d,dt)) ((f,ft),(h,ht))
    change rectangularProductChoi L M ((a,b),(c,d)) ((e,f),(g,h)) *
        jointTensor (rectangularProductChoi L M) n (s (atl,bt),t (ct,dt)) (s (et,ft),t (gt,ht)) =
      (L (a,c) (e,g) * jointTensor L n (atl,ct) (et,gt)) *
        (M (b,d) (f,h) * jointTensor M n (bt,dt) (ft,ht))
    rw [hh, rectangularProductChoi]
    ring

private theorem choi_outer_reindex {ι η ν ξ : Type*} [Fintype ι] [Fintype η]
    (f : ι ≃ η) (g : ν ≃ ξ) (J : Square (η × ξ)) (x y : η → ℂ) :
    choiAction (J.submatrix (regroup f g) (regroup f g)) (outer (x ∘ f) (y ∘ f)) =
      (choiAction J (outer x y)).submatrix g g := by
  ext a b
  let h (i j : η) := J (i,g a) (j,g b) * (x i * star (y j))
  change (∑ i, ∑ j, h (f i) (f j)) = ∑ i, ∑ j, h i j
  calc
    _ = ∑ i, ∑ j, h (f i) j := Finset.sum_congr rfl fun i _ => Equiv.sum_comp f (h (f i))
    _ = _ := Equiv.sum_comp f (fun i => ∑ j, h i j)

private theorem joint_posDef {ι ν : Type} [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    (L : Square (ι × ν)) (hL : L.PosDef) (n : ℕ) : (jointTensor L n).PosDef := by
  classical
  have h (k : ℕ) : (tensorPower L k).PosDef := by
    induction k with
    | zero => exact (Matrix.PosDef.one : (1 : Square Unit).PosDef)
    | succ k ih => exact finite_kronecker_posDef hL ih
  exact (h n).submatrix (choiShuffle n).injective

theorem rectangular_weak_all_copies {ι η ν ξ : Type}
    [Fintype ι] [Fintype η] [Fintype ν] [Fintype ξ]
    [DecidableEq ι] [DecidableEq η] [DecidableEq ν] [DecidableEq ξ]
    (L : Square (ι × ν)) (M : Square (η × ξ)) (hL : L.PosDef) (hM : M.PosSemidef)
    (Q : Square ((ι × η) × (ν × ξ))) (u : ι × η → ℂ)
    (hP : (rectangularProductChoi L M + Q).PosSemidef)
    (hD : (rectangularProductChoi L M - Q).PosSemidef)
    (hQ : (transposeInput Q).PosSemidef)
    (hk : ∀ i a b, ∑ j, (rectangularProductChoi L M - Q) (i,a) (j,b) * star (u j) = 0)
    (n : ℕ) (x₀ x₁ : PowerIndex ν n → ℂ) (y₀ y₁ : PowerIndex ξ n → ℂ) :
    let R := (tensorPower (choiAction (rectangularProductChoi L M) (outer u u)) n).submatrix
      (choiShuffle n) (choiShuffle n)
    let pop x y := (sesq R (productKet x y) (productKet x y)).re
    ‖sesq R (productKet x₀ y₀) (productKet x₁ y₁)‖ ≤
      Real.sqrt (pop x₀ y₀ * pop x₀ y₁) + Real.sqrt (pop x₁ y₀ * pop x₁ y₁) +
        2 * Real.sqrt (pop x₀ y₁ * pop x₁ y₀) := by
  let J := rectangularProductChoi L M
  let e : (PowerIndex ι n × PowerIndex η n) ≃ PowerIndex (ι × η) n := choiShuffle n
  let f : (PowerIndex ν n × PowerIndex ξ n) ≃ PowerIndex (ν × ξ) n := choiShuffle n
  let un := tensorVector u n
  let Ln := jointTensor L n
  let Mn := jointTensor M n
  have himage : (tensorPower (choiAction J (outer u u)) n).submatrix f f =
      choiAction (rectangularProductChoi Ln Mn) (outer (un ∘ e) (un ∘ e)) := by
    rw [← rectangular_joint_product, choi_outer_reindex, jointTensor_action_outer]
  dsimp only
  change let R := (tensorPower (choiAction J (outer u u)) n).submatrix f f
    let pop x y := (sesq R (productKet x y) (productKet x y)).re
    ‖sesq R (productKet x₀ y₀) (productKet x₁ y₁)‖ ≤
      Real.sqrt (pop x₀ y₀ * pop x₀ y₁) + Real.sqrt (pop x₁ y₀ * pop x₁ y₁) +
        2 * Real.sqrt (pop x₀ y₁ * pop x₁ y₀)
  rw [himage]
  exact rectangular_weak_rank_one Ln Mn (joint_posDef L hL n)
    ((tensor_power_posSemidef M hM n).submatrix (choiShuffle n)) (un ∘ e) x₀ x₁ y₀ y₁ (by
    intro v
    let V := v ∘ e.symm
    have hv : V ∘ e = v := by funext i; simp [V]
    have hw : (tensorVector u n - V) ∘ e = un ∘ e - v := by
      funext i
      simp [un,V,Function.comp_def]
    have hDn : (jointTensor J n - jointTensor Q n).PosSemidef :=
      (all_copies_choi_sandwich J Q hP hD n).2.submatrix (choiShuffle n)
    have hQn : (transposeInput (jointTensor Q n)).PosSemidef := by
      rw [jointTensor_transpose]
      exact (tensor_power_posSemidef (transposeInput Q) hQ n).submatrix (choiShuffle n)
    have raw := restricted_block_from_choi (jointTensor J n) (jointTensor Q n)
      (tensorVector u n) V hDn hQn (jointTensor_kernel J Q u hk n)
    have reindex (x y : PowerIndex (ι × η) n → ℂ) :
        (choiAction (jointTensor J n) (outer x y)).submatrix f f =
          choiAction (rectangularProductChoi Ln Mn) (outer (x ∘ e) (y ∘ e)) := by
      rw [← rectangular_joint_product, choi_outer_reindex]
    have hb := raw.submatrix (Sum.map f f)
    simpa only [fromBlocks_submatrix_sumMap, reindex, hv, hw] using hb)

end WernerStage22
