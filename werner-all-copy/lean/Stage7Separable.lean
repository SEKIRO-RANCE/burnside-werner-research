import FilterTensor
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

variable {ι η ν ξ ο κ : Type} [Fintype ι] [Fintype η]
    [Fintype ν] [Fintype ξ] [Fintype ο] [Fintype κ]

def sepBranch (S : Square (ι × η)) (A : Matrix ν ι ℂ) (B : Matrix ξ η ℂ) : Square (ν × ξ) :=
  (A ⊗ₖ B) * S * (A ⊗ₖ B)ᴴ

def sepSum {ι η ν ξ γ : Type} [Fintype ι] [Fintype η] [Fintype γ]
    (S : Square (ι × η)) (A : γ → Matrix ν ι ℂ) (B : γ → Matrix ξ η ℂ) : Square (ν × ξ) :=
  ∑ j, sepBranch S (A j) (B j)

def SepReach (S : Square (ι × η)) (T : Square (ν × ξ)) : Prop :=
  ∃ m : ℕ, ∃ A : Fin m → Matrix ν ι ℂ, ∃ B : Fin m → Matrix ξ η ℂ, T = sepSum S A B

omit [Fintype ν] [Fintype ξ] in
theorem sepSum_reachable {γ : Type} [Fintype γ] (S : Square (ι × η))
    (A : γ → Matrix ν ι ℂ) (B : γ → Matrix ξ η ℂ) : SepReach S (sepSum S A B) := by
  classical
  let e := (Fintype.equivFin γ).symm
  exact ⟨_, A ∘ e, B ∘ e, (e.sum_comp fun j => sepBranch S (A j) (B j)).symm⟩

omit [Fintype ν] [Fintype ξ] in
theorem sepBranch_reachable (S : Square (ι × η)) (A : Matrix ν ι ℂ) (B : Matrix ξ η ℂ) :
    SepReach S (sepBranch S A B) := by
  refine ⟨1, fun _ => A, fun _ => B, ?_⟩
  simp [sepSum]

theorem SepReach.trans {S : Square (ι × η)} {T : Square (ν × ξ)} {R : Square (ο × κ)}
    (hST : SepReach S T) (hTR : SepReach T R) : SepReach S R := by
  obtain ⟨m,A,B,rfl⟩ := hST
  obtain ⟨n,C,D,rfl⟩ := hTR
  have he : sepSum (sepSum S A B) C D =
      sepSum S (fun z : Fin n × Fin m => C z.1 * A z.2) (fun z => D z.1 * B z.2) := by
    unfold sepSum
    rw [Fintype.sum_prod_type]
    simp only [sepBranch, Matrix.mul_sum, Matrix.sum_mul, mul_kronecker_mul, conjTranspose_mul,
      Matrix.mul_assoc]
  rw [he]
  apply sepSum_reachable

omit [Fintype ν] [Fintype ξ] in
theorem SepReach.posSemidef {S : Square (ι × η)} {T : Square (ν × ξ)}
    (hST : SepReach S T) (hS : S.PosSemidef) : T.PosSemidef := by
  obtain ⟨m,A,B,rfl⟩ := hST
  exact Matrix.posSemidef_sum _ (fun j _ => hS.mul_mul_conjTranspose_same _)

def pairPack {α β γ δ α' β' γ' δ' : Type}
    (X : Matrix (α × β) (α' × β') ℂ) (Y : Matrix (γ × δ) (γ' × δ') ℂ) :
    Matrix ((α × γ) × (β × δ)) ((α' × γ') × (β' × δ')) ℂ :=
  (X ⊗ₖ Y).submatrix (Equiv.prodProdProdComm α γ β δ) (Equiv.prodProdProdComm α' γ' β' δ')

omit [Fintype ι] [Fintype η] [Fintype ν] [Fintype ξ] in
private theorem pack_kronecker {ι₁ η₁ ν₁ ξ₁ : Type} (A : Matrix ν ι ℂ) (B : Matrix ξ η ℂ)
    (C : Matrix ν₁ ι₁ ℂ) (D : Matrix ξ₁ η₁ ℂ) :
    pairPack (A ⊗ₖ B) (C ⊗ₖ D) = (A ⊗ₖ C) ⊗ₖ (B ⊗ₖ D) := by
  ext i j
  change (A i.1.1 j.1.1 * B i.2.1 j.2.1) * (C i.1.2 j.1.2 * D i.2.2 j.2.2) =
    (A i.1.1 j.1.1 * C i.1.2 j.1.2) * (B i.2.1 j.2.1 * D i.2.2 j.2.2)
  ring

private theorem pack_branch {ι₁ η₁ ν₁ ξ₁ : Type} [Fintype ι₁] [Fintype η₁]
    (S : Square (ι × η)) (S₁ : Square (ι₁ × η₁)) (A : Matrix ν ι ℂ) (B : Matrix ξ η ℂ)
    (C : Matrix ν₁ ι₁ ℂ) (D : Matrix ξ₁ η₁ ℂ) :
    pairPack (sepBranch S A B) (sepBranch S₁ C D) =
      sepBranch (pairPack S S₁) (A ⊗ₖ C) (B ⊗ₖ D) := by
  simp only [sepBranch]
  rw [← pack_kronecker]
  simp only [pairPack, mul_kronecker_mul, conjTranspose_submatrix,
    ← conjTranspose_kronecker, submatrix_mul_equiv]

theorem SepReach.pack {ι₁ η₁ ν₁ ξ₁ : Type} [Fintype ι₁] [Fintype η₁]
    {S : Square (ι × η)} {S₁ : Square (ι₁ × η₁)} {T : Square (ν × ξ)} {T₁ : Square (ν₁ × ξ₁)}
    (h : SepReach S T) (h₁ : SepReach S₁ T₁) : SepReach (pairPack S S₁) (pairPack T T₁) := by
  obtain ⟨m,A,B,rfl⟩ := h
  obtain ⟨n,C,D,rfl⟩ := h₁
  have he : pairPack (sepSum S A B) (sepSum S₁ C D) =
      sepSum (pairPack S S₁) (fun z : Fin m × Fin n => A z.1 ⊗ₖ C z.2)
        (fun z => B z.1 ⊗ₖ D z.2) := by
    unfold sepSum
    rw [Fintype.sum_prod_type]
    simp_rw [← pack_branch]
    ext p q
    simp [pairPack, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply sepSum_reachable

theorem SepReach.reindex_input {S : Square (ι × η)} {T : Square (ν × ξ)}
    (h : SepReach S T) (e : ο ≃ ι) (f : κ ≃ η) :
    SepReach (S.submatrix (e.prodCongr f) (e.prodCongr f)) T := by
  obtain ⟨m,A,B,rfl⟩ := h
  refine ⟨m, fun j => (A j).submatrix id e, fun j => (B j).submatrix id f, ?_⟩
  apply Finset.sum_congr rfl
  intro j _
  have hK : (A j).submatrix id e ⊗ₖ (B j).submatrix id f =
      (A j ⊗ₖ B j).submatrix id (e.prodCongr f) := rfl
  simp only [sepBranch]
  rw [hK, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  rfl

private def doubleWord (k : ℕ) : Index 8 (2*k) ≃ Index 8 k × Index 8 k :=
  (wordGroup 2 k).trans (piFinTwoEquiv fun _ => Index 8 k)

theorem rhoCopies_twice (k : ℕ) : rhoCopies (2*k) =
    (pairPack (rhoCopies k) (rhoCopies k)).submatrix
      ((doubleWord k).prodCongr (doubleWord k)) ((doubleWord k).prodCongr (doubleWord k)) := by
  ext p q
  rw [rhoCopies_group, Fin.prod_univ_two]
  rfl

theorem SepReach.double_copies {k : ℕ} {T : Square Qubit} (h : SepReach (rhoCopies k) T) :
    SepReach (rhoCopies (2*k)) (pairPack T T) := by
  rw [rhoCopies_twice]
  exact (h.pack h).reindex_input (doubleWord k) (doubleWord k)

end WernerStage7
