import Challenge
import Mathlib.Tactic

open Matrix
open scoped BigOperators

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

private lemma delta_commute {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (a b : ι) :
    (delta a b : R) = delta b a := by simp [delta, eq_comm]

private lemma delta_prod {ι η R : Type*} [DecidableEq ι] [DecidableEq η] [Semiring R]
    (a b : ι) (c d : η) : (delta (a,c) (b,d) : R) = delta a b * delta c d := by
  by_cases h : a=b <;> by_cases h' : c=d <;> simp [delta, Prod.mk.injEq, *]

private lemma sum_loop (r c : ℚ) : (∑ i : Fin 8, r * delta i i * c) = 8 * r * c := by
  simp [delta]
  ring

private lemma sum_cup (x y : Fin 8) (r c : ℚ) :
    (∑ i : Fin 8, r * delta i x * delta i y * c) = r * delta x y * c := by
  simp [delta, mul_ite, ite_mul, eq_comm]

/-- Summation over the repeated input label contracts each permutation diagram. -/
theorem appendix_q40_contracted (a b c d e f : Fin 8) :
    (∑ i : Fin 8, appendixQ40At 1 ((a,b),(c,d)) ((i,i),(e,f))) =
      3600 * delta a b * delta c e * delta d f
      + 7400 * delta a f * delta b d * delta c e
      - 2160 * delta a e * delta b c * delta d f
      - 4440 * delta a e * delta b d * delta c f := by
  change (∑ i : Fin 8, ((88 : ℚ) * delta a i * delta i b * delta c e * delta d f +
    ((77 : ℚ) * delta a i * delta i b * delta c f * delta d e +
    ((16 : ℚ) * delta a i * delta i e * delta c b * delta d f +
    ((24 : ℚ) * delta a i * delta i e * delta c f * delta d b +
    ((24 : ℚ) * delta a i * delta i f * delta c b * delta d e +
    ((16 : ℚ) * delta a i * delta i f * delta c e * delta d b +
    ((380 : ℚ) * delta a b * delta i i * delta c e * delta d f +
    ((40 : ℚ) * delta a b * delta i i * delta c f * delta d e +
    ((-288 : ℚ) * delta a b * delta i e * delta c i * delta d f +
    ((128 : ℚ) * delta a b * delta i e * delta c f * delta d i +
    ((-525 : ℚ) * delta a b * delta i f * delta c i * delta d e +
    ((760 : ℚ) * delta a b * delta i f * delta c e * delta d i +
    ((-288 : ℚ) * delta a e * delta i i * delta c b * delta d f +
    ((-525 : ℚ) * delta a e * delta i i * delta c f * delta d b +
    ((884 : ℚ) * delta a e * delta i b * delta c i * delta d f +
    ((-876 : ℚ) * delta a e * delta i b * delta c f * delta d i +
    ((612 : ℚ) * delta a e * delta i f * delta c i * delta d b +
    ((-756 : ℚ) * delta a e * delta i f * delta c b * delta d i +
    ((128 : ℚ) * delta a f * delta i i * delta c b * delta d e +
    ((760 : ℚ) * delta a f * delta i i * delta c e * delta d b +
    ((-876 : ℚ) * delta a f * delta i b * delta c i * delta d e +
    ((2060 : ℚ) * delta a f * delta i b * delta c e * delta d i +
    ((-756 : ℚ) * delta a f * delta i e * delta c i * delta d b +
    ((-172 : ℚ) * delta a f * delta i e * delta c b * delta d i +
    (0)))))))))))))))))))))))))) = _
  calc
    _ = ∑ i : Fin 8, ((88 : ℚ) * delta i a * delta i b * (delta c e * delta d f) +
    ((77 : ℚ) * delta i a * delta i b * (delta c f * delta d e) +
    ((16 : ℚ) * delta i a * delta i e * (delta b c * delta d f) +
    ((24 : ℚ) * delta i a * delta i e * (delta b d * delta c f) +
    ((24 : ℚ) * delta i a * delta i f * (delta b c * delta d e) +
    ((16 : ℚ) * delta i a * delta i f * (delta b d * delta c e) +
    ((380 : ℚ) * (delta i i) * (delta a b * delta c e * delta d f) +
    ((40 : ℚ) * (delta i i) * (delta a b * delta c f * delta d e) +
    ((-288 : ℚ) * delta i c * delta i e * (delta a b * delta d f) +
    ((128 : ℚ) * delta i d * delta i e * (delta a b * delta c f) +
    ((-525 : ℚ) * delta i c * delta i f * (delta a b * delta d e) +
    ((760 : ℚ) * delta i d * delta i f * (delta a b * delta c e) +
    ((-288 : ℚ) * (delta i i) * (delta a e * delta b c * delta d f) +
    ((-525 : ℚ) * (delta i i) * (delta a e * delta b d * delta c f) +
    ((884 : ℚ) * delta i b * delta i c * (delta a e * delta d f) +
    ((-876 : ℚ) * delta i b * delta i d * (delta a e * delta c f) +
    ((612 : ℚ) * delta i c * delta i f * (delta a e * delta b d) +
    ((-756 : ℚ) * delta i d * delta i f * (delta a e * delta b c) +
    ((128 : ℚ) * (delta i i) * (delta a f * delta b c * delta d e) +
    ((760 : ℚ) * (delta i i) * (delta a f * delta b d * delta c e) +
    ((-876 : ℚ) * delta i b * delta i c * (delta a f * delta d e) +
    ((2060 : ℚ) * delta i b * delta i d * (delta a f * delta c e) +
    ((-756 : ℚ) * delta i c * delta i e * (delta a f * delta b d) +
    ((-172 : ℚ) * delta i d * delta i e * (delta a f * delta b c) +
    (0))))))))))))))))))))))))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [delta_commute a i, delta_commute c b, delta_commute d b, delta_commute c i, delta_commute d i]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, add_zero, sum_loop, sum_cup]
      ring

/-- The corresponding contraction of the local-map Choi tensor. -/
theorem appendix_j40_contracted (a b c d e f : Fin 8) :
    (∑ i : Fin 8, (40 : ℚ) * appendixJ ((a,b),(c,d)) ((i,i),(e,f))) =
      3600 * delta a b * delta c e * delta d f
      + 7400 * delta a f * delta b d * delta c e
      - 2160 * delta a e * delta b c * delta d f
      - 4440 * delta a e * delta b d * delta c f := by
  calc
    _ = ∑ i : Fin 8, ((3600 : ℚ) * delta i a * delta i b * (delta c e * delta d f) +
      (7400 : ℚ) * delta i a * delta i f * (delta b d * delta c e) +
      (-2160 : ℚ) * delta i b * delta i c * (delta a e * delta d f) +
      (-4440 : ℚ) * delta i c * delta i f * (delta a e * delta b d)) := by
      apply Finset.sum_congr rfl
      intro i _
      change (40 : ℚ) * ((5 * delta (a,c) (i,e) - 3 * delta (a,c) (e,i)) *
        (18 * delta (b,d) (i,f) + 37 * delta b d * delta i f)) = _
      simp only [delta_prod, delta_commute a i, delta_commute b i, delta_commute c i]
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, sum_cup]; ring

theorem appendix_exact_kernel :
    ∀ p : Four 8, ∀ y : Pair 8, ∑ i : Fin 8, appendixGram 1 p ((i,i),y) = 0 := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨e,f⟩
  change (∑ i : Fin 8, ((40 : ℚ) * appendixJ ((a,b),(c,d)) ((i,i),(e,f)) -
    appendixQ40At 1 ((a,b),(c,d)) ((i,i),(e,f)))) = 0
  rw [Finset.sum_sub_distrib, appendix_j40_contracted, appendix_q40_contracted, sub_self]

theorem appendix_complex_kernel (p : Four 8) (y : Pair 8) :
    ∑ i : Fin 8, ((appendixJ.map Rat.cast - appendixQ.map Rat.cast) : Square (Four 8))
      p ((i,i),y) = 0 := by
  have hcast (r : Four 8) :
      (appendixGram 1 p r : ℂ) = (40 : ℂ) *
        ((appendixJ.map Rat.cast - appendixQ.map Rat.cast) : Square (Four 8)) p r := by
    change (((40 : ℚ) * appendixJ p r - appendixQ40At 1 p r : ℚ) : ℂ) =
      (40 : ℂ) * ((appendixJ p r : ℂ) - ((1 / 40 : ℚ) * appendixQ40At 1 p r : ℚ))
    push_cast
    ring
  have h := congrArg (fun r : ℚ => (r : ℂ)) (appendix_exact_kernel p y)
  push_cast at h
  simp_rw [hcast, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end WernerStage7
