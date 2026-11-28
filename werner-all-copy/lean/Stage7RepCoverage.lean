import Stage7PhaseOrbits
import Stage7GramWords

namespace WernerStage7

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
open WernerStage7Blocks in
private theorem enumerate_bob (b : Fin 5) (a : Fin 8) : ∀ j k l : Fin 8,
    (∀ t, phase 1 ((a,j),(k,l)) t = phase 1 (appendixRepresentative 0 b) t) →
    ∃ i : Fin (blockSize b), repWord 0 b i = ((a,j),(k,l)) := by
  fin_cases b <;> fin_cases a <;> decide

open WernerStage7Blocks in
/-- The tabulated coordinates cover each representative phase fibre in full. -/
theorem representative_surjective (kind : Fin 3) (b : Fin 5) (x : Four 8)
    (hx : phase (appendixSite kind) x = phase (appendixSite kind) (appendixRepresentative kind b)) :
    ∃ i : Fin (blockSize b), repWord kind b i = x := by
  by_cases h : kind = 2
  · subst kind
    have hr : appendixRepresentative 2 b = flipInput (appendixRepresentative 0 b) := rfl
    obtain ⟨i, hi⟩ := enumerate_bob b x.1.2 x.1.1 x.2.1 x.2.2 (by
      intro j
      rw [flip_swaps_phase, show phase 1 (appendixRepresentative 0 b) =
        phase 0 (appendixRepresentative 2 b) by rw [hr, ← flip_swaps_phase]; rfl]
      exact congrFun hx j)
    exact ⟨i, by simpa [repWord, flipInput] using congrArg flipInput hi⟩
  · obtain ⟨i, hi⟩ := enumerate_bob b x.1.1 x.1.2 x.2.1 x.2.2 (by
      intro j
      simpa [appendixSite, appendixRepresentative, h] using congrFun hx j)
    exact ⟨i, by simpa [repWord, h] using hi⟩

end WernerStage7
