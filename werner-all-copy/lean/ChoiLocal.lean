import Proofs
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

private lemma sum_delta_left {d : ℕ} (x : Fin d) (f : Fin d → ℂ) :
    (∑ i, delta i x * f i) = f x := by
  simp [delta, ite_mul]

private lemma sum_delta_right {d : ℕ} (x : Fin d) (f : Fin d → ℂ) :
    (∑ i, delta x i * f i) = f x := by
  simp [delta, ite_mul]

private lemma sum_pair_delta {d : ℕ} (f : Pair d → ℂ) :
    (∑ i : Pair d, f i * delta i.1 i.2) = ∑ i : Fin d, f (i,i) := by
  simp [Fintype.sum_prod_type, delta, mul_ite]

private lemma delta_prod {ι η R : Type*} [DecidableEq ι] [DecidableEq η] [Semiring R]
    (a b : ι) (c d : η) : (delta (a,c) (b,d) : R) = delta a b * delta c d := by
  by_cases h : a = b <;> by_cases h' : c = d <;> simp [delta, Prod.mk.injEq, *]

private lemma delta_self {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (x : ι) :
    (delta x x : R) = 1 := by simp [delta]

private lemma delta_comm {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (x y : ι) :
    (delta x y : R) = delta y x := by simp [delta, eq_comm]

private lemma delta_sq {ι : Type*} [DecidableEq ι] (x y : ι) :
    (delta x y : ℂ) * delta x y = delta x y := by
  by_cases h : x = y <;> simp [delta, h]

theorem family_image (d : ℕ) (a t b c : ℂ) :
    choiAction (familyChoi d a t b c) (outer (maximallyCorrelated d) (maximallyCorrelated d)) =
      (((d : ℂ) * a - t) * b + a * c) • (1 : Square (Pair d)) -
        (t * c) • swapMatrix d := by
  apply Matrix.ext
  intro x y
  rcases x with ⟨x₀,x₁⟩
  rcases y with ⟨y₀,y₁⟩
  let J := familyChoi d a t b c
  have hs (p q : Fin d) : star (delta p q : ℂ) = delta p q := by
    by_cases h : p = q <;> simp [delta,h]
  have hCollapse (f : Pair d → Pair d → ℂ) :
      (∑ p : Pair d, ∑ q : Pair d, f p q * (delta p.1 p.2 * star (delta q.1 q.2))) =
        ∑ p : Fin d, ∑ q : Fin d, f (p,p) (q,q) := by
    simp only [hs, ← mul_assoc]
    simp_rw [sum_pair_delta, mul_comm _ (delta _ _ : ℂ), ← Finset.mul_sum]
    simp_rw [mul_comm (delta _ _ : ℂ), sum_pair_delta]
  have hId : (1 : Square (Pair d)) (x₀,x₁) (y₀,y₁) = delta x₀ y₀ * delta x₁ y₁ := by
    rw [Matrix.one_apply]
    exact delta_prod x₀ y₀ x₁ y₁
  change (∑ p : Pair d, ∑ q : Pair d,
      J (p,(x₀,x₁)) (q,(y₀,y₁)) * (delta p.1 p.2 * star (delta q.1 q.2))) = _
  rw [hCollapse]
  change (∑ p : Fin d, ∑ q : Fin d,
      (a * delta (p,x₀) (q,y₀) - t * delta (p,x₀) (y₀,q)) *
      (b * delta (p,x₁) (q,y₁) + c * delta p x₁ * delta q y₁)) =
      (((d : ℂ) * a - t) * b + a * c) * (1 : Square (Pair d)) (x₀,x₁) (y₀,y₁) -
      (t*c) * swapMatrix d (x₀,x₁) (y₀,y₁)
  rw [hId]
  change _ = (((d : ℂ) * a - t) * b + a * c) * (delta x₀ y₀ * delta x₁ y₁) -
      (t*c) * delta (x₀,x₁) (y₁,y₀)
  simp only [delta_prod]
  calc
    _ = ∑ p : Fin d, ∑ q : Fin d,
      (delta p q * (a*b*delta x₀ y₀*delta x₁ y₁) +
        delta p q * (a*c*delta x₀ y₀*delta p x₁*delta q y₁) -
        delta p q * (t*b*delta p y₀*delta x₀ q*delta x₁ y₁) -
        delta q y₁ * (t*c*delta p y₀*delta x₀ q*delta p x₁)) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      linear_combination (a*b*delta x₀ y₀*delta x₁ y₁) * delta_sq p q
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_delta_left, sum_delta_right]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h₁ (p : Fin d) : a*c*delta x₀ y₀*delta p x₁*delta p y₁ =
          delta p x₁ * (a*c*delta x₀ y₀*delta p y₁) := by ring
      have h₂ (p : Fin d) : t*b*delta p y₀*delta x₀ p*delta x₁ y₁ =
          delta p y₀ * (t*b*delta x₀ p*delta x₁ y₁) := by ring
      have h₃ (p : Fin d) : t*c*delta p y₀*delta x₀ y₁*delta p x₁ =
          delta p y₀ * (t*c*delta x₀ y₁*delta p x₁) := by ring
      simp only [h₁, h₂, h₃, sum_delta_left, delta_comm y₀ x₁]
      ring

theorem one_copy_local_image :
    choiAction (familyChoi 8 (5 : ℂ) 3 18 37)
      (outer (maximallyCorrelated 8) (maximallyCorrelated 8)) = (37 * 1448 : ℂ) • werner8Pair := by
  rw [family_image]
  apply Matrix.ext
  intro i j
  change (((8 : ℂ) * 5 - 3) * 18 + 5 * 37) * (1 : Square (Pair 8)) i j -
    (3 * 37) * swapMatrix 8 i j = 37 * 1448 * ((1 / 1448) *
      (23 * (1 : Square (Pair 8)) i j - 3 * swapMatrix 8 i j))
  ring

end WernerStage7
