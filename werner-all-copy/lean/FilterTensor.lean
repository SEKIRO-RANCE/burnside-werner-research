import Stage7BellAssembly
import ChoiTensor
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

def wordGroup (n k : ℕ) : Index 8 (n*k) ≃ (Fin n → Index 8 k) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv x := by
    funext i
    change x (finProdFinEquiv ((finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2)) = x i
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv x := by
    funext i j
    change x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = x i j
    rw [Equiv.symm_apply_apply]

def filterTensor {k : ℕ} (A : LocalFilter k) (n : ℕ) : LocalFilter (n*k) :=
  fun x p => ∏ i : Fin n, A x (wordGroup n k p i)

def pairGroup (n k : ℕ) :
    (Index 8 (n*k) × Index 8 (n*k)) ≃ (Fin n → Index 8 k × Index 8 k) where
  toFun x i := (wordGroup n k x.1 i, wordGroup n k x.2 i)
  invFun x := ((wordGroup n k).symm (fun i => (x i).1), (wordGroup n k).symm (fun i => (x i).2))
  left_inv x := by
    rcases x with ⟨x,y⟩
    simp
  right_inv x := by
    funext i
    change (wordGroup n k ((wordGroup n k).symm fun i => (x i).1) i,
      wordGroup n k ((wordGroup n k).symm fun i => (x i).2) i) = x i
    simp

theorem rhoCopies_group (n k : ℕ) (p q : Index 8 (n*k) × Index 8 (n*k)) :
    rhoCopies (n*k) p q = ∏ i : Fin n, rhoCopies k (pairGroup n k p i) (pairGroup n k q i) := by
  change (∏ i : Fin (n*k), werner8Pair (p.1 i,p.2 i) (q.1 i,q.2 i)) =
    ∏ i : Fin n, ∏ j : Fin k, werner8Pair
      (p.1 (finProdFinEquiv (i,j)),p.2 (finProdFinEquiv (i,j)))
      (q.1 (finProdFinEquiv (i,j)),q.2 (finProdFinEquiv (i,j)))
  let g (i : Fin (n*k)) := werner8Pair (p.1 i,p.2 i) (q.1 i,q.2 i)
  calc
    _ = ∏ i : Fin n × Fin k, g (finProdFinEquiv i) := (Equiv.prod_comp finProdFinEquiv g).symm
    _ = _ := Fintype.prod_prod_type (fun i : Fin n × Fin k => g (finProdFinEquiv i))

theorem kraus_entry {k : ℕ} (A B : LocalFilter k) (r s : Qubit) :
    krausBranch A B r s = ∑ q : Index 8 k × Index 8 k, ∑ p : Index 8 k × Index 8 k,
      A r.1 p.1 * B r.2 p.2 * rhoCopies k p q * star (A s.1 q.1 * B s.2 q.2) := by
  change (∑ q : Index 8 k × Index 8 k, (∑ p : Index 8 k × Index 8 k,
      A r.1 p.1 * B r.2 p.2 * rhoCopies k p q) * star (A s.1 q.1 * B s.2 q.2)) = _
  simp only [Finset.sum_mul]

theorem kraus_tensor_entry {k : ℕ} (A B : LocalFilter k) (n : ℕ) (r s : Qubit) :
    krausBranch (filterTensor A n) (filterTensor B n) r s = (krausBranch A B r s) ^ n := by
  let κ := Index 8 k × Index 8 k
  let f (q p : κ) : ℂ :=
    A r.1 p.1 * B r.2 p.2 * rhoCopies k p q * star (A s.1 q.1 * B s.2 q.2)
  let e := pairGroup n k
  have hprod (q p : Index 8 (n*k) × Index 8 (n*k)) :
      filterTensor A n r.1 p.1 * filterTensor B n r.2 p.2 * rhoCopies (n*k) p q *
        star (filterTensor A n s.1 q.1 * filterTensor B n s.2 q.2) =
      ∏ i : Fin n, f (e q i) (e p i) := by
    rw [rhoCopies_group]
    change ((∏ i : Fin n, A r.1 ((e p i).1)) * (∏ i : Fin n, B r.2 ((e p i).2))) *
      (∏ i : Fin n, rhoCopies k (e p i) (e q i)) *
      star ((∏ i : Fin n, A s.1 ((e q i).1)) * (∏ i : Fin n, B s.2 ((e q i).2))) = _
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    change _ * starRingEnd ℂ (∏ i : Fin n, A s.1 ((e q i).1) * B s.2 ((e q i).2)) = _
    rw [map_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [kraus_entry, kraus_entry]
  simp only [hprod]
  change (∑ q, ∑ p, ∏ i : Fin n, f (e q i) (e p i)) = (∑ q, ∑ p, f q p) ^ n
  have hsumq : (∑ q, ∑ p, ∏ i : Fin n, f (e q i) (e p i)) =
      ∑ q : Fin n → κ, ∑ p, ∏ i : Fin n, f (q i) (e p i) :=
    Equiv.sum_comp e (fun q : Fin n → κ => ∑ p : Index 8 (n*k) × Index 8 (n*k),
      ∏ i : Fin n, f (q i) (e p i))
  rw [hsumq]
  calc
    _ = ∑ q : Fin n → κ, ∑ p : Fin n → κ, ∏ i : Fin n, f (q i) (p i) := by
      apply Finset.sum_congr rfl
      intro q _
      exact Equiv.sum_comp e (fun p : Fin n → κ => ∏ i : Fin n, f (q i) (p i))
    _ = ∑ q : Fin n → κ, ∏ i : Fin n, ∑ p : κ, f (q i) p := by
      apply Finset.sum_congr rfl
      intro q _
      exact (Fintype.prod_sum (fun i : Fin n => fun p : κ => f (q i) p)).symm
    _ = ∏ _i : Fin n, ∑ q : κ, ∑ p : κ, f q p :=
      (Fintype.prod_sum (fun _i : Fin n => fun q : κ => ∑ p : κ, f q p)).symm
    _ = _ := by simp

end WernerStage7
