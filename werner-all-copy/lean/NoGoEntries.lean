import Challenge
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private lemma sum_right {d : ℕ} (i : Fin d) (f : Fin d → ℂ) :
    (∑ j, delta i j * f j) = f i := by simp [delta,ite_mul]

private lemma sum_left {d : ℕ} (i : Fin d) (f : Fin d → ℂ) :
    (∑ j, delta j i * f j) = f i := by simp [delta,ite_mul]

private lemma delta_pair {d : ℕ} (a b c e : Fin d) :
    (delta (a,b) (c,e) : ℂ) = delta a c * delta b e := by
  by_cases h : a = c <;> by_cases h' : b = e <;> simp [delta, Prod.mk.injEq,h,h']

theorem family_choi_entry {d : ℕ} (a t b c : ℂ) (X : Square (Pair d)) (i j p q : Fin d) :
    choiAction (familyChoi d a t b c) X (i,j) (p,q) =
      a*b*delta i p*delta j q*X.trace +
      a*c*delta i p*(∑ s, X (s,j) (s,q)) -
      t*b*delta j q*(∑ s, X (p,s) (i,s)) -
      t*c*X (p,j) (i,q) := by
  change (∑ x : Pair d, ∑ y : Pair d, ((a * delta (x.1,i) (y.1,p) -
      t * delta (x.1,i) (p,y.1)) * (b * delta (x.2,j) (y.2,q) +
      c * delta x.2 j * delta y.2 q)) * X x y) = _
  simp only [Fintype.sum_prod_type, delta_pair]
  calc
    _ = ∑ x₀ : Fin d, ∑ x₁ : Fin d, ∑ y₀ : Fin d, ∑ y₁ : Fin d,
        (delta x₁ y₁ * (delta x₀ y₀ * (a*b*delta i p*delta j q*X (x₀,x₁) (y₀,y₁))) +
         delta y₁ q * (delta x₀ y₀ * (delta x₁ j * (a*c*delta i p*X (x₀,x₁) (y₀,y₁)))) -
         delta x₁ y₁ * (delta i y₀ * (delta x₀ p * (t*b*delta j q*X (x₀,x₁) (y₀,y₁)))) -
         delta y₁ q * (delta i y₀ * (delta x₀ p * (delta x₁ j * (t*c*X (x₀,x₁) (y₀,y₁)))))) := by
      apply Finset.sum_congr rfl
      intro x₀ _
      apply Finset.sum_congr rfl
      intro x₁ _
      apply Finset.sum_congr rfl
      intro y₀ _
      apply Finset.sum_congr rfl
      intro y₁ _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_right, sum_left]
      have h01 (x₀ : Fin d) : (∑ x₁, delta x₁ j * (a*c*delta i p*X (x₀,x₁) (x₀,q))) =
          a*c*delta i p*X (x₀,j) (x₀,q) := sum_left _ _
      have h10 (x₀ : Fin d) :
          (∑ x₁, delta x₀ p * (t*b*delta j q*X (x₀,x₁) (i,x₁))) =
          delta x₀ p * (t*b*delta j q*(∑ x₁, X (x₀,x₁) (i,x₁))) := by
        simp only [Finset.mul_sum]
      have h11 (x₀ : Fin d) :
          (∑ x₁, delta x₀ p * (delta x₁ j * (t*c*X (x₀,x₁) (i,q)))) =
            delta x₀ p * (t*c*X (x₀,j) (i,q)) := by
        rw [← Finset.mul_sum, sum_left]
      simp only [h01, h10, h11, sum_left, ← Finset.mul_sum, Matrix.trace, Fintype.sum_prod_type,
        Matrix.diag_apply]

end WernerStage7
