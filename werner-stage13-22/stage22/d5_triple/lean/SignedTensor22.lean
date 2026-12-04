module

public import D5TransferImports20
public import FiniteMatrixTensor22
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace WernerStage7
end WernerStage7

namespace WernerStage8
end WernerStage8

open Matrix
open scoped ComplexOrder Kronecker

namespace WernerStage22

open WernerStage7 (Square PowerIndex tensorPower)
attribute [local instance] WernerStage7.powerIndexFintype

set_option allowUnsafeReducibility true in
attribute [local reducible] WernerStage7.Square WernerStage8.Square WernerStage8.Pair WernerStage8.Index

theorem tensor_power_posSemidef {ι : Type} [Fintype ι] (J : Square ι)
    (hJ : J.PosSemidef) (n : ℕ) : (tensorPower J n).PosSemidef := by
  induction n with
  | zero => exact (PosSemidef.one : (1 : Square Unit).PosSemidef)
  | succ n ih => exact finite_kronecker_posSemidef hJ ih

theorem rho_copies_posSemidef {d : ℕ} {α : ℝ}
    (h : (WernerStage8.rhoW d α).PosSemidef) (k : ℕ) :
    (WernerStage8.rhoCopies d k α).PosSemidef := by
  have hs := (tensor_power_posSemidef (WernerStage8.rhoW d α) h k).submatrix
    (WernerStage8.copyShuffle d k)
  rwa [WernerStage8.tensorPower_pair_word] at hs

private theorem signed_tensor {ι η : Type} [Fintype ι] [Fintype η]
    (J Q : Square ι) (K R : Square η)
    (hjp : (J + Q).PosSemidef) (hjm : (J - Q).PosSemidef)
    (hkp : (K + R).PosSemidef) (hkm : (K - R).PosSemidef) :
    (J ⊗ₖ K + Q ⊗ₖ R).PosSemidef ∧ (J ⊗ₖ K - Q ⊗ₖ R).PosSemidef := by
  have hp : J ⊗ₖ K + Q ⊗ₖ R =
      (1 / 2 : ℝ) • ((J + Q) ⊗ₖ (K + R) + (J - Q) ⊗ₖ (K - R)) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [Algebra.smul_def]
    ring
  have hm : J ⊗ₖ K - Q ⊗ₖ R =
      (1 / 2 : ℝ) • ((J - Q) ⊗ₖ (K + R) + (J + Q) ⊗ₖ (K - R)) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [Algebra.smul_def]
    ring
  rw [hp, hm]
  exact ⟨((finite_kronecker_posSemidef hjp hkp).add
    (finite_kronecker_posSemidef hjm hkm)).smul (by norm_num),
    ((finite_kronecker_posSemidef hjm hkp).add
    (finite_kronecker_posSemidef hjp hkm)).smul (by norm_num)⟩

theorem all_copies_choi_sandwich {ι : Type} [Fintype ι] (J Q : Square ι)
    (hjp : (J + Q).PosSemidef) (hjm : (J - Q).PosSemidef) (n : ℕ) :
    (tensorPower J n + tensorPower Q n).PosSemidef ∧
    (tensorPower J n - tensorPower Q n).PosSemidef := by
  induction n with
  | zero =>
    change ((1 : Square Unit) + 1).PosSemidef ∧ ((1 : Square Unit) - 1).PosSemidef
    exact ⟨PosSemidef.one.add PosSemidef.one, by simp [PosSemidef.zero]⟩
  | succ n ih =>
    exact signed_tensor J Q (tensorPower J n) (tensorPower Q n) hjp hjm ih.1 ih.2

end WernerStage22
