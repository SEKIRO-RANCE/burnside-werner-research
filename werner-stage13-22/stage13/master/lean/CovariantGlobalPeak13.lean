import PeakGramData13_8
import PeakGramData13_9
import PeakGramData13_28
import PeakGramData13_30
import PeakGramData13_10_21
import PeakGramData13_22_36
import PeakGramData13_37_48
import PeakGramData13_49_60
import PeakGramData13_61_72
import PeakGramData13_73_84
import PeakGramData13_85_96
import PeakGramData13_97_108
import PeakGramData13_109_120
import PeakGramData13_121_132
import PeakGramData13_133_144
import PeakGramData13_145_156
import PeakGramData13_157_165
import CovariantPhysicalPeak13

namespace WernerStage13

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

theorem unique_global_peak_d29 :
    ∀ d : ℕ, 8 ≤ d → d ≠ 29 → rMaxCov d < rMaxCov 29 := by
  apply unique_global_peak_d29_of_finite_witness_bounds
  intro d hd hu hne w hw
  interval_cases d using hd, hu
  · exact peak_feasible_d8 hw
  · exact peak_feasible_d9 hw
  · exact peak_feasible_d10 hw
  · exact peak_feasible_d11 hw
  · exact peak_feasible_d12 hw
  · exact peak_feasible_d13 hw
  · exact peak_feasible_d14 hw
  · exact peak_feasible_d15 hw
  · exact peak_feasible_d16 hw
  · exact peak_feasible_d17 hw
  · exact peak_feasible_d18 hw
  · exact peak_feasible_d19 hw
  · exact peak_feasible_d20 hw
  · exact peak_feasible_d21 hw
  · exact peak_feasible_d22 hw
  · exact peak_feasible_d23 hw
  · exact peak_feasible_d24 hw
  · exact peak_feasible_d25 hw
  · exact peak_feasible_d26 hw
  · exact peak_feasible_d27 hw
  · exact peak_feasible_d28 hw
  · omega
  · exact peak_feasible_d30 hw
  · exact peak_feasible_d31 hw
  · exact peak_feasible_d32 hw
  · exact peak_feasible_d33 hw
  · exact peak_feasible_d34 hw
  · exact peak_feasible_d35 hw
  · exact peak_feasible_d36 hw
  · exact peak_feasible_d37 hw
  · exact peak_feasible_d38 hw
  · exact peak_feasible_d39 hw
  · exact peak_feasible_d40 hw
  · exact peak_feasible_d41 hw
  · exact peak_feasible_d42 hw
  · exact peak_feasible_d43 hw
  · exact peak_feasible_d44 hw
  · exact peak_feasible_d45 hw
  · exact peak_feasible_d46 hw
  · exact peak_feasible_d47 hw
  · exact peak_feasible_d48 hw
  · exact peak_feasible_d49 hw
  · exact peak_feasible_d50 hw
  · exact peak_feasible_d51 hw
  · exact peak_feasible_d52 hw
  · exact peak_feasible_d53 hw
  · exact peak_feasible_d54 hw
  · exact peak_feasible_d55 hw
  · exact peak_feasible_d56 hw
  · exact peak_feasible_d57 hw
  · exact peak_feasible_d58 hw
  · exact peak_feasible_d59 hw
  · exact peak_feasible_d60 hw
  · exact peak_feasible_d61 hw
  · exact peak_feasible_d62 hw
  · exact peak_feasible_d63 hw
  · exact peak_feasible_d64 hw
  · exact peak_feasible_d65 hw
  · exact peak_feasible_d66 hw
  · exact peak_feasible_d67 hw
  · exact peak_feasible_d68 hw
  · exact peak_feasible_d69 hw
  · exact peak_feasible_d70 hw
  · exact peak_feasible_d71 hw
  · exact peak_feasible_d72 hw
  · exact peak_feasible_d73 hw
  · exact peak_feasible_d74 hw
  · exact peak_feasible_d75 hw
  · exact peak_feasible_d76 hw
  · exact peak_feasible_d77 hw
  · exact peak_feasible_d78 hw
  · exact peak_feasible_d79 hw
  · exact peak_feasible_d80 hw
  · exact peak_feasible_d81 hw
  · exact peak_feasible_d82 hw
  · exact peak_feasible_d83 hw
  · exact peak_feasible_d84 hw
  · exact peak_feasible_d85 hw
  · exact peak_feasible_d86 hw
  · exact peak_feasible_d87 hw
  · exact peak_feasible_d88 hw
  · exact peak_feasible_d89 hw
  · exact peak_feasible_d90 hw
  · exact peak_feasible_d91 hw
  · exact peak_feasible_d92 hw
  · exact peak_feasible_d93 hw
  · exact peak_feasible_d94 hw
  · exact peak_feasible_d95 hw
  · exact peak_feasible_d96 hw
  · exact peak_feasible_d97 hw
  · exact peak_feasible_d98 hw
  · exact peak_feasible_d99 hw
  · exact peak_feasible_d100 hw
  · exact peak_feasible_d101 hw
  · exact peak_feasible_d102 hw
  · exact peak_feasible_d103 hw
  · exact peak_feasible_d104 hw
  · exact peak_feasible_d105 hw
  · exact peak_feasible_d106 hw
  · exact peak_feasible_d107 hw
  · exact peak_feasible_d108 hw
  · exact peak_feasible_d109 hw
  · exact peak_feasible_d110 hw
  · exact peak_feasible_d111 hw
  · exact peak_feasible_d112 hw
  · exact peak_feasible_d113 hw
  · exact peak_feasible_d114 hw
  · exact peak_feasible_d115 hw
  · exact peak_feasible_d116 hw
  · exact peak_feasible_d117 hw
  · exact peak_feasible_d118 hw
  · exact peak_feasible_d119 hw
  · exact peak_feasible_d120 hw
  · exact peak_feasible_d121 hw
  · exact peak_feasible_d122 hw
  · exact peak_feasible_d123 hw
  · exact peak_feasible_d124 hw
  · exact peak_feasible_d125 hw
  · exact peak_feasible_d126 hw
  · exact peak_feasible_d127 hw
  · exact peak_feasible_d128 hw
  · exact peak_feasible_d129 hw
  · exact peak_feasible_d130 hw
  · exact peak_feasible_d131 hw
  · exact peak_feasible_d132 hw
  · exact peak_feasible_d133 hw
  · exact peak_feasible_d134 hw
  · exact peak_feasible_d135 hw
  · exact peak_feasible_d136 hw
  · exact peak_feasible_d137 hw
  · exact peak_feasible_d138 hw
  · exact peak_feasible_d139 hw
  · exact peak_feasible_d140 hw
  · exact peak_feasible_d141 hw
  · exact peak_feasible_d142 hw
  · exact peak_feasible_d143 hw
  · exact peak_feasible_d144 hw
  · exact peak_feasible_d145 hw
  · exact peak_feasible_d146 hw
  · exact peak_feasible_d147 hw
  · exact peak_feasible_d148 hw
  · exact peak_feasible_d149 hw
  · exact peak_feasible_d150 hw
  · exact peak_feasible_d151 hw
  · exact peak_feasible_d152 hw
  · exact peak_feasible_d153 hw
  · exact peak_feasible_d154 hw
  · exact peak_feasible_d155 hw
  · exact peak_feasible_d156 hw
  · exact peak_feasible_d157 hw
  · exact peak_feasible_d158 hw
  · exact peak_feasible_d159 hw
  · exact peak_feasible_d160 hw
  · exact peak_feasible_d161 hw
  · exact peak_feasible_d162 hw
  · exact peak_feasible_d163 hw
  · exact peak_feasible_d164 hw
  · exact peak_feasible_d165 hw

#print axioms unique_global_peak_d29

theorem physical_unique_global_peak_d29 :
    ∀ d : ℕ, 8 ≤ d → d ≠ 29 → rMaxPhysicalCov d < rMaxPhysicalCov 29 :=
  physical_unique_peak_of_normalized_peak unique_global_peak_d29

#print axioms physical_unique_global_peak_d29

end WernerStage13
