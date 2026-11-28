import CoherenceReduction
import EffectPullback
import Stage7EffectSplit

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev OneLocal (k : ℕ) := PowerIndex (Fin 8) k

def sideBasis (k : ℕ) : (OneLocal k × OneLocal k) ≃ CopyPair k := choiShuffle k

def localKet {k : ℕ} (A : LocalFilter k) (i : Fin 2) : OneLocal k → ℂ :=
  fun x => star (A i ((wordPower (Fin 8) k).symm x))

private lemma localKet_prod {k : ℕ} (A B : LocalFilter k) (a : Qubit) (p : OneLocal k × OneLocal k) :
    filterKet A B a (sideBasis k p) = localKet A a.1 p.1 * localKet B a.2 p.2 := by
  simp [filterKet, sideBasis, copyShuffle, localKet, star_mul, mul_comm]

private theorem joint_family_factor (a t b c : ℂ) (k : ℕ) (p q r s : OneLocal k × OneLocal k) :
    jointTensor (familyChoi 8 a t b c) k (sideBasis k p, sideBasis k q) (sideBasis k r, sideBasis k s) =
      jointTensor (choiL 8 a t) k (p.1,q.1) (r.1,s.1) *
      jointTensor (choiM 8 b c) k (p.2,q.2) (r.2,s.2) := by
  induction k with
  | zero =>
    change (1 : ℂ) = 1 * 1
    simp
  | succ k ih =>
    rcases p with ⟨⟨p₁, pt₁⟩,⟨p₂, pt₂⟩⟩
    rcases q with ⟨⟨q₁, qt₁⟩,⟨q₂, qt₂⟩⟩
    rcases r with ⟨⟨r₁, rt₁⟩,⟨r₂, rt₂⟩⟩
    rcases s with ⟨⟨s₁, st₁⟩,⟨s₂, st₂⟩⟩
    change jointTensor (familyChoi 8 a t b c) (k+1)
      (((p₁,p₂),sideBasis k (pt₁,pt₂)),((q₁,q₂),sideBasis k (qt₁,qt₂)))
      (((r₁,r₂),sideBasis k (rt₁,rt₂)),((s₁,s₂),sideBasis k (st₁,st₂))) =
      jointTensor (choiL 8 a t) (k+1) ((p₁,pt₁),(q₁,qt₁)) ((r₁,rt₁),(s₁,st₁)) *
      jointTensor (choiM 8 b c) (k+1) ((p₂,pt₂),(q₂,qt₂)) ((r₂,rt₂),(s₂,st₂))
    simp only [jointTensor_succ, ih, familyChoi]
    ring

def EffA {k : ℕ} (A : LocalFilter k) (i : Fin 2) : Square (OneLocal k) :=
  pullEffect (jointTensor (choiL 8 (5 : ℂ) 3) k) (localKet A i)

def EffB {k : ℕ} (B : LocalFilter k) (j : Fin 2) : Square (OneLocal k) :=
  pullEffect (jointTensor (choiM 8 (18 : ℂ) 37) k) (localKet B j)

theorem localL_pd : (choiL 8 (5 : ℂ) 3).PosDef := by
  have h : choiL 8 (5 : ℂ) 3 = (2 : Square (Pair 8)) + (3 : ℝ) • (1 - swapMatrix 8) := by
    apply Matrix.ext
    intro p q
    have h2 : (2 : Square (Pair 8)) p q = 2 * delta p q := by
      simp [Matrix.ofNat_apply, delta, mul_ite]
    change 5 * delta p q - 3 * delta p (q.2,q.1) =
      (2 : Square (Pair 8)) p q + ((3 : ℝ) : ℂ) * ((1 : Square (Pair 8)) p q - delta p (q.2,q.1))
    rw [h2]
    have h1 : (1 : Square (Pair 8)) p q = delta p q := by simp [Matrix.one_apply, delta]
    rw [h1]
    norm_num
    ring
  rw [h]
  exact (PosDef.ofNat 2).add_posSemidef ((swap_psd 8).smul (show (0 : ℝ) ≤ 3 by norm_num))

theorem localM_pd : (choiM 8 (18 : ℂ) 37).PosDef := by
  have h : choiM 8 (18 : ℂ) 37 = (18 : Square (Pair 8)) +
      (37 : ℝ) • outer (maximallyCorrelated 8) (maximallyCorrelated 8) := by
    apply Matrix.ext
    intro p q
    have h18 : (18 : Square (Pair 8)) p q = 18 * delta p q := by
      simp [Matrix.ofNat_apply, delta, mul_ite]
    have hs (x y : Fin 8) : star (delta x y : ℂ) = delta x y := by
      by_cases hh : x = y <;> simp [delta,hh]
    change 18 * delta p q + 37 * delta p.1 p.2 * delta q.1 q.2 =
      (18 : Square (Pair 8)) p q + ((37 : ℝ) : ℂ) * (delta p.1 p.2 * star (delta q.1 q.2))
    rw [h18, hs]
    norm_num
    ring
  rw [h]
  exact (PosDef.ofNat 18).add_posSemidef
    ((posSemidef_vecMulVec_self_star _).smul (show (0 : ℝ) ≤ 37 by norm_num))

private theorem joint_pd {ι η : Type} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : J.PosDef) (k : ℕ) :
    (jointTensor J k).PosDef := by
  have h (n : ℕ) : (tensorPower J n).PosDef := by
    classical
    induction n with
    | zero => exact (PosDef.one : (1 : Square Unit).PosDef)
    | succ n ih => exact hJ.kronecker ih
  exact (h k).submatrix (choiShuffle k).injective

theorem effA_psd {k : ℕ} (A : LocalFilter k) (i : Fin 2) : (EffA A i).PosSemidef :=
  pullEffect_psd _ (joint_pd _ localL_pd k).posSemidef _

theorem effB_psd {k : ℕ} (B : LocalFilter k) (j : Fin 2) : (EffB B j).PosSemidef :=
  pullEffect_psd _ (joint_pd _ localM_pd k).posSemidef _

theorem effA_sum_pd {k : ℕ} (A : LocalFilter k) (hA : A ≠ 0) :
    (EffA A 0 + EffA A 1).PosDef := by
  have h : localKet A 0 ≠ 0 ∨ localKet A 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hA
    apply Matrix.ext
    intro i x
    fin_cases i
    · have hx := congrFun hn.1 (wordPower (Fin 8) k x)
      simp only [localKet, Equiv.symm_apply_apply, Pi.zero_apply, star_eq_zero] at hx
      exact hx
    · have hx := congrFun hn.2 (wordPower (Fin 8) k x)
      simp only [localKet, Equiv.symm_apply_apply, Pi.zero_apply, star_eq_zero] at hx
      exact hx
  rcases h with h | h
  · exact (pullEffect_pd _ (joint_pd _ localL_pd k) _ h).add_posSemidef (effA_psd A 1)
  · rw [add_comm]
    exact (pullEffect_pd _ (joint_pd _ localL_pd k) _ h).add_posSemidef (effA_psd A 0)

theorem local_effect_tensor {k : ℕ} (A B : LocalFilter k) (i j : Fin 2) :
    (pullEffect (jointTensor (appendixJ.map Rat.cast) k) (filterKet A B (i,j))).submatrix
      (sideBasis k) (sideBasis k) = EffA A i ⊗ₖ EffB B j := by
  let a := localKet A i
  let b := localKet B j
  let x := filterKet A B (i,j)
  let e := sideBasis k
  let L := jointTensor (choiL 8 (5 : ℂ) 3) k
  let M := jointTensor (choiM 8 (18 : ℂ) 37) k
  let J := jointTensor (familyChoi 8 (5 : ℂ) 3 18 37) k
  rw [appendixJ_complex]
  apply Matrix.ext
  intro p q
  let f (r s : CopyPair k) := star (x r) * J (e q,r) (e p,s) * x s
  change (∑ r, ∑ s, f r s) = _
  calc
    _ = ∑ r, ∑ s, f (e r) (e s) := by
      rw [show (∑ r, ∑ s, f r s) = ∑ r, ∑ s, f (e r) s from
        (Equiv.sum_comp e (fun r : CopyPair k => ∑ s : CopyPair k, f r s)).symm]
      apply Finset.sum_congr rfl
      intro r _
      exact (Equiv.sum_comp e (fun s : CopyPair k => f (e r) s)).symm
    _ = _ := by
      have hf (r s : OneLocal k × OneLocal k) :
          f (e r) (e s) = (star (a r.1) * L (q.1,r.1) (p.1,s.1) * a s.1) *
            (star (b r.2) * M (q.2,r.2) (p.2,s.2) * b s.2) := by
        dsimp only [f]
        rw [show J (e q,e r) (e p,e s) = _ from joint_family_factor 5 3 18 37 k q r p s]
        have hx (y : OneLocal k × OneLocal k) : x (e y) = a y.1 * b y.2 := localKet_prod A B (i,j) y
        rw [hx, hx, star_mul]
        ring
      simp only [hf]
      change _ = (∑ r, ∑ s, star (a r) * L (q.1,r) (p.1,s) * a s) *
        (∑ r, ∑ s, star (b r) * M (q.2,r) (p.2,s) * b s)
      simp_rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]

end WernerStage7
