import Stage7Purification
import Stage7NoGoSeven

open Matrix WernerStage7

namespace WernerStage7Master

theorem negative_q_to_seed (k : ℕ) (X : Square (Fin (8^k)))
    (hr : X.rank ≤ 2) (hQ : Q_dk 8 k (-3/23) X < 0) :
    ∃ A B : LocalFilter k, 0 < (krausBranch A B).trace.re ∧
      (krausBranch A B).trace.re / 2 < bellNumerator (krausBranch A B) :=
  seed_from_negative_Q k (rho_copies_psd k) X hr hQ

theorem fidelity_bound_implies_undistillability : MainA → MainB := mainA_implies_mainB

theorem two_to_seven_no_go : LowerDimensionalNoGo := lower_dimensional_no_go

#print axioms negative_q_to_seed
#print axioms fidelity_bound_implies_undistillability
#print axioms two_to_seven_no_go

end WernerStage7Master
