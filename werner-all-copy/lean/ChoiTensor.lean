import Proofs
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

instance powerIndexFintype {ι : Type} [Fintype ι] :
    (n : ℕ) → Fintype (PowerIndex ι n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := powerIndexFintype (ι := ι) n
    inferInstanceAs (Fintype (ι × PowerIndex ι n))

def choiShuffle {ι η : Type} :
    (n : ℕ) → (PowerIndex ι n × PowerIndex η n) ≃ PowerIndex (ι × η) n
  | 0 => ⟨fun _ => (), fun _ => ((),()),
      by rintro ⟨⟨⟩,⟨⟩⟩; rfl, by rintro ⟨⟩; rfl⟩
  | n+1 =>
    { toFun := fun p => ((p.1.1,p.2.1), choiShuffle n (p.1.2,p.2.2))
      invFun := fun q =>
        let r := (choiShuffle n).symm q.2
        ((q.1.1,r.1),(q.1.2,r.2))
      left_inv := by
        rintro ⟨⟨i,l⟩,⟨a,m⟩⟩
        simp only [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨⟨i,a⟩,l⟩
        simp only [Prod.mk.eta, Equiv.apply_symm_apply] }

def jointTensor {ι η : Type} (J : Square (ι × η)) (n : ℕ) :
    Square (PowerIndex ι n × PowerIndex η n) :=
  (tensorPower J n).submatrix (choiShuffle n) (choiShuffle n)

def tensorVector {ι : Type} (u : ι → ℂ) : (n : ℕ) → PowerIndex ι n → ℂ
  | 0 => fun _ => 1
  | n+1 => fun x => u x.1 * tensorVector u n x.2

theorem jointTensor_succ {ι η : Type} (J : Square (ι × η)) (n : ℕ)
    (i j : ι) (a b : η) (x y : PowerIndex ι n) (z w : PowerIndex η n) :
    jointTensor J (n+1) ((i,x),(a,z)) ((j,y),(b,w)) =
      J (i,a) (j,b) * jointTensor J n (x,z) (y,w) := rfl

private theorem jointTensor_zero {ι η : Type} (J : Square (ι × η))
    (p q : PowerIndex ι 0 × PowerIndex η 0) : jointTensor J 0 p q = 1 := by
  rfl

theorem tensorPower_psd {ι : Type} [Fintype ι]
    (J : Square ι) (h : J.PosSemidef) (n : ℕ) : (tensorPower J n).PosSemidef := by
  induction n with
  | zero => exact (PosSemidef.one : (1 : Square Unit).PosSemidef)
  | succ n hn => exact h.kronecker hn

theorem jointTensor_transpose {ι η : Type} (J : Square (ι × η)) (n : ℕ) :
    transposeInput (jointTensor J n) = jointTensor (transposeInput J) n := by
  induction n with
  | zero =>
    apply Matrix.ext
    intro p q
    change jointTensor J 0 (q.1,p.2) (p.1,q.2) = _
    rw [jointTensor_zero, jointTensor_zero]
  | succ n hn =>
    apply Matrix.ext
    rintro ⟨⟨i,l⟩,⟨a,x⟩⟩ ⟨⟨j,m⟩,⟨b,y⟩⟩
    change jointTensor J (n+1) ((j,m),(a,x)) ((i,l),(b,y)) = _
    rw [jointTensor_succ, jointTensor_succ]
    have hentry := congrFun (congrFun hn (l,x)) (m,y)
    change jointTensor J n (m,x) (l,y) = jointTensor (transposeInput J) n (l,x) (m,y) at hentry
    rw [hentry]
    rfl

private theorem contraction_succ {ι η : Type} [Fintype ι]
    (J : Square (ι × η)) (u : ι → ℂ) (n : ℕ)
    (i : ι) (a b : η) (x : PowerIndex ι n) (z w : PowerIndex η n) :
    (∑ y : PowerIndex ι (n+1), jointTensor J (n+1) ((i,x),(a,z)) (y,(b,w)) *
      star (tensorVector u (n+1) y)) =
      (∑ j, J (i,a) (j,b) * star (u j)) *
      (∑ y : PowerIndex ι n, jointTensor J n (x,z) (y,w) * star (tensorVector u n y)) := by
  change (∑ y : ι × PowerIndex ι n, _) = _
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change jointTensor J (n+1) ((i,x),(a,z)) ((j,y),(b,w)) *
    star (u j * tensorVector u n y) = _
  rw [jointTensor_succ, star_mul]
  ring

theorem jointTensor_kernel {ι η : Type} [Fintype ι]
    (J Q : Square (ι × η)) (u : ι → ℂ)
    (hk : ∀ i a b, ∑ j, (J - Q) (i,a) (j,b) * star (u j) = 0) (n : ℕ) :
    ∀ i a b, ∑ j, (jointTensor J n - jointTensor Q n) (i,a) (j,b) * star (tensorVector u n j) = 0 := by
  have hk' i a b : (∑ j, J (i,a) (j,b) * star (u j)) =
      ∑ j, Q (i,a) (j,b) * star (u j) := by
    have h := hk i a b
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  induction n with
  | zero =>
    intro i a b
    simp only [Matrix.sub_apply, jointTensor_zero, sub_self, zero_mul, Finset.sum_const_zero]
  | succ n hn =>
    rintro ⟨i,x⟩ ⟨a,z⟩ ⟨b,w⟩
    have hn' := hn x z w
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib] at hn' ⊢
    rw [contraction_succ, contraction_succ, hk' i a b, sub_eq_zero.mp hn', sub_self]

theorem all_copies_block_from_choi {ι η : Type} [Fintype ι] [Fintype η]
    (J Q : Square (ι × η)) (u : ι → ℂ)
    (hP : (J + Q).PosSemidef) (hD : (J - Q).PosSemidef)
    (hQ : (transposeInput Q).PosSemidef)
    (hk : ∀ i a b, ∑ j, (J - Q) (i,a) (j,b) * star (u j) = 0)
    (n : ℕ) (v : PowerIndex ι n → ℂ) :
    let C := choiAction (jointTensor J n)
    let w := tensorVector u n - v
    (fromBlocks (C (outer w w)) (C (outer v w)) (C (outer w v)) (C (outer v v))).PosSemidef := by
  apply restricted_block_from_choi (jointTensor J n) (jointTensor Q n) (tensorVector u n) v
  · have h := (all_copies_choi_sandwich J Q hP hD n).2.submatrix (choiShuffle n)
    exact h
  · rw [jointTensor_transpose]
    exact (tensorPower_psd (transposeInput Q) hQ n).submatrix (choiShuffle n)
  · exact jointTensor_kernel J Q u hk n

theorem jointTensor_action_outer {ι η : Type} [Fintype ι]
    (J : Square (ι × η)) (u v : ι → ℂ) (n : ℕ) :
    choiAction (jointTensor J n) (outer (tensorVector u n) (tensorVector v n)) =
      tensorPower (choiAction J (outer u v)) n := by
  induction n with
  | zero =>
    apply Matrix.ext
    rintro ⟨⟩ ⟨⟩
    change (∑ p : Unit, ∑ q : Unit, jointTensor J 0 (p,()) (q,()) * (1 * star (1 : ℂ))) = 1
    simp [jointTensor_zero]
  | succ n hn =>
    apply Matrix.ext
    rintro ⟨a,x⟩ ⟨b,y⟩
    have hentry := congrFun (congrFun hn x) y
    change (∑ p : ι × PowerIndex ι n, ∑ q : ι × PowerIndex ι n,
      jointTensor J (n+1) (p,(a,x)) (q,(b,y)) *
        ((u p.1 * tensorVector u n p.2) * star (v q.1 * tensorVector v n q.2))) =
      (choiAction J (outer u v)) a b * tensorPower (choiAction J (outer u v)) n x y
    rw [← hentry]
    change _ = (∑ i, ∑ j, J (i,a) (j,b) * (u i * star (v j))) *
      (∑ l : PowerIndex ι n, ∑ m : PowerIndex ι n,
        jointTensor J n (l,x) (m,y) * (tensorVector u n l * star (tensorVector v n m)))
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [jointTensor_succ, star_mul]
    ring

def wordPower (ι : Type) : (n : ℕ) → (Fin n → ι) ≃ PowerIndex ι n
  | 0 => ⟨fun _ => (), fun _ => Fin.elim0, fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
  | n+1 =>
    { toFun := fun x => (x 0, wordPower ι n (Fin.tail x))
      invFun := fun x => Fin.cons x.1 ((wordPower ι n).symm x.2)
      left_inv := by
        intro x
        simp only [Equiv.symm_apply_apply, Fin.cons_self_tail]
      right_inv := by
        rintro ⟨a,x⟩
        simp only [Fin.cons_zero, Fin.tail_cons, Equiv.apply_symm_apply] }

def copyShuffle (n : ℕ) : (Index 8 n × Index 8 n) ≃ PowerIndex (Pair 8) n :=
  ((wordPower (Fin 8) n).prodCongr (wordPower (Fin 8) n)).trans (choiShuffle n)

theorem tensorPower_pair_word (M : Square (Pair 8)) (n : ℕ) :
    (tensorPower M n).submatrix (copyShuffle n) (copyShuffle n) =
      fun p q => ∏ i : Fin n, M (p.1 i,p.2 i) (q.1 i,q.2 i) := by
  induction n with
  | zero =>
    apply Matrix.ext
    intro p q
    change (1 : Square Unit) () () = ∏ i : Fin 0, M (p.1 i,p.2 i) (q.1 i,q.2 i)
    simp
  | succ n hn =>
    apply Matrix.ext
    intro p q
    rw [show (∏ i : Fin (n+1), M (p.1 i,p.2 i) (q.1 i,q.2 i)) =
        _ from Fin.prod_univ_succ _]
    change M (p.1 0,p.2 0) (q.1 0,q.2 0) *
      ((tensorPower M n).submatrix (copyShuffle n) (copyShuffle n))
        (Fin.tail p.1,Fin.tail p.2) (Fin.tail q.1,Fin.tail q.2) = _
    rw [hn]
    rfl

theorem rho_copies_psd (n : ℕ) : (rhoCopies n).PosSemidef := by
  have h := (tensorPower_psd werner8Pair werner8_state.1 n).submatrix (copyShuffle n)
  rwa [tensorPower_pair_word] at h

end WernerStage7
