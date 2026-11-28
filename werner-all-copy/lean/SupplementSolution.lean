import Stage7Purification
import Stage7NoGoSeven

namespace WernerStage7SupplementAudit

open WernerStage7

theorem main_a_implies_main_b : MainA → MainB := mainA_implies_mainB

theorem main_b : MainB := werner_Q_all_copies

theorem lower_no_go : LowerDimensionalNoGo := lower_dimensional_no_go

end WernerStage7SupplementAudit

#print axioms WernerStage7SupplementAudit.main_a_implies_main_b
#print axioms WernerStage7SupplementAudit.main_b
#print axioms WernerStage7SupplementAudit.lower_no_go
