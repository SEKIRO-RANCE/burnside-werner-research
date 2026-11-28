import Challenge
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace WernerStage7

def orbitRelabel (e : Equiv.Perm (Fin 8)) (x : Four 8) : Four 8 :=
  ((e x.1.1, e x.1.2), (e x.2.1, e x.2.2))

private def δ (x j : Fin 8) : ℤ := delta x j

private def signPhase (p a c d : Fin 8) (j : Fin 8) : ℤ := δ p j - δ a j - δ c j - δ d j

private theorem phase_at_bob (x : Four 8) (j : Fin 8) :
    phase 1 x j = signPhase x.1.2 x.1.1 x.2.1 x.2.2 j := by
  have hx : coord x 1 = x.1.2 := rfl
  simp only [phase, signPhase, δ, hx]
  ring

private theorem phase_at_alice (x : Four 8) (j : Fin 8) :
    phase 0 x j = signPhase x.1.1 x.1.2 x.2.1 x.2.2 j := by
  simp only [phase, signPhase, δ, coord, Matrix.cons_val_zero]
  ring

private theorem map_two {a b : Fin 8} (ab : a ≠ b) :
    ∃ e : Equiv.Perm (Fin 8), e a = 0 ∧ e b = 1 := by
  let f : Fin 2 → Fin 8 := ![a,b]
  have hi : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  have ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f (Fin.castLE (by decide : 2 ≤ 8)) hi
    (Fin.castLE_injective _)
  exact ⟨e, he 0, he 1⟩

private theorem map_three {a b c : Fin 8} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ e : Equiv.Perm (Fin 8), e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  let f : Fin 3 → Fin 8 := ![a,b,c]
  have hi : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  have ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f (Fin.castLE (by decide : 3 ≤ 8)) hi
    (Fin.castLE_injective _)
  exact ⟨e, he 0, he 1, he 2⟩

private theorem map_four {a b c d : Fin 8}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ e : Equiv.Perm (Fin 8), e a = 0 ∧ e b = 1 ∧ e c = 2 ∧ e d = 3 := by
  let f : Fin 4 → Fin 8 := ![a,b,c,d]
  have hi : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  have ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f (Fin.castLE (by decide : 4 ≤ 8)) hi
    (Fin.castLE_injective _)
  exact ⟨e, he 0, he 1, he 2, he 3⟩

private def canonicalPhase (b : Fin 5) (j : Fin 8) : ℤ :=
  ![(-δ 0 j - δ 0 j), (-δ 0 j - δ 1 j), (δ 0 j - 3 * δ 1 j),
    (δ 0 j - 2 * δ 1 j - δ 2 j), (δ 0 j - δ 1 j - δ 2 j - δ 3 j)] b

private theorem normalize_cancelled (a b : Fin 8) : ∃ k : Fin 5, ∃ e : Equiv.Perm (Fin 8),
    ∀ j : Fin 8, -δ (e a) j - δ (e b) j = canonicalPhase k j := by
  by_cases h : a = b
  · subst b
    refine ⟨0, Equiv.swap a 0, fun j => ?_⟩
    simp [canonicalPhase]
  · obtain ⟨e, ha, hb⟩ := map_two h
    refine ⟨1, e, fun j => ?_⟩
    simp [canonicalPhase, ha, hb]

private theorem normalized_sign (p a c d : Fin 8) : ∃ k : Fin 5, ∃ e : Equiv.Perm (Fin 8),
    ∀ j : Fin 8, signPhase (e p) (e a) (e c) (e d) j = canonicalPhase k j := by
  by_cases pa : p = a
  · obtain ⟨k, e, he⟩ := normalize_cancelled c d
    exact ⟨k, e, fun j => by simpa [signPhase, pa] using he j⟩
  by_cases pc : p = c
  · obtain ⟨k, e, he⟩ := normalize_cancelled a d
    refine ⟨k, e, fun j => ?_⟩
    rw [← he j]
    simp only [signPhase, pc]
    ring
  by_cases pd : p = d
  · obtain ⟨k, e, he⟩ := normalize_cancelled a c
    refine ⟨k, e, fun j => ?_⟩
    rw [← he j]
    simp only [signPhase, pd]
    ring
  by_cases ac : a = c
  · by_cases ad : a = d
    · obtain ⟨e, hp, ha⟩ := map_two pa
      refine ⟨2, e, fun j => ?_⟩
      rw [← ac, ← ad]
      simp [signPhase, canonicalPhase, hp, ha]
      ring
    · obtain ⟨e, hp, ha, hd⟩ := map_three pa pd ad
      refine ⟨3, e, fun j => ?_⟩
      rw [← ac]
      simp [signPhase, canonicalPhase, hp, ha, hd]
      ring
  by_cases ad : a = d
  · obtain ⟨e, hp, ha, hc⟩ := map_three pa pc ac
    refine ⟨3, e, fun j => ?_⟩
    rw [← ad]
    simp [signPhase, canonicalPhase, hp, ha, hc]
    ring
  by_cases cd : c = d
  · obtain ⟨e, hp, hc, ha⟩ := map_three pc pa (Ne.symm ac)
    refine ⟨3, e, fun j => ?_⟩
    rw [← cd]
    simp [signPhase, canonicalPhase, hp, ha, hc]
    ring
  obtain ⟨e, hp, ha, hc, hd⟩ := map_four pa pc pd ac ad cd
  exact ⟨4, e, fun j => by simp [signPhase, canonicalPhase, hp, ha, hc, hd]⟩

private theorem representative_signature (kind : Fin 3) (k : Fin 5) (j : Fin 8) :
    phase (appendixSite kind) (appendixRepresentative kind k) j = canonicalPhase k j := by
  fin_cases kind <;> fin_cases k <;>
    simp [appendixSite, appendixRepresentative, phase_at_alice, phase_at_bob, signPhase, canonicalPhase] <;> ring

/-- All phase weights are sent to one of five representative weights by relabeling. -/
theorem phase_orbits (kind : Fin 3) (x : Four 8) :
    ∃ b : Fin 5, ∃ e : Equiv.Perm (Fin 8),
      phase (appendixSite kind) (orbitRelabel e x) =
      phase (appendixSite kind) (appendixRepresentative kind b) := by
  by_cases h : kind = 2
  · obtain ⟨b, e, he⟩ := normalized_sign x.1.1 x.1.2 x.2.1 x.2.2
    refine ⟨b, e, funext fun j => ?_⟩
    rw [representative_signature]
    simpa [appendixSite, h, phase_at_alice, orbitRelabel] using he j
  · obtain ⟨b, e, he⟩ := normalized_sign x.1.2 x.1.1 x.2.1 x.2.2
    refine ⟨b, e, funext fun j => ?_⟩
    rw [representative_signature]
    simpa [appendixSite, h, phase_at_bob, orbitRelabel] using he j

theorem flip_swaps_phase (x : Four 8) :
    phase 1 ((x.1.2,x.1.1), x.2) = phase 0 x := by
  funext j
  simp only [phase_at_bob, phase_at_alice]

end WernerStage7
