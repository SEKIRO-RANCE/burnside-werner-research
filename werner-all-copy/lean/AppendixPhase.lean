import Challenge
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

def relabel (e : Equiv.Perm (Fin 8)) : Equiv.Perm (Four 8) :=
  (e.prodCongr e).prodCongr (e.prodCongr e)

private theorem coord_relabel (e : Equiv.Perm (Fin 8)) (p : Four 8) (i : Fin 4) :
    coord (relabel e p) i = e (coord p i) := by
  fin_cases i <;> rfl

private theorem delta_relabel {ι η R : Type*} [DecidableEq ι] [DecidableEq η]
    [Zero R] [One R] (e : ι ≃ η) (a b : ι) :
    (delta (e a) (e b) : R) = delta a b := by simp [delta, e.injective.eq_iff]

theorem phase_relabel (e : Equiv.Perm (Fin 8)) (s : Fin 4) (p : Four 8) (j : Fin 8) :
    phase s (relabel e p) (e j) = phase s p j := by
  simp only [phase, coord_relabel]
  change 2 * delta (e (coord p s)) (e j) - delta (e p.1.1) (e j) - delta (e p.1.2) (e j) -
    delta (e p.2.1) (e j) - delta (e p.2.2) (e j) = _
  simp only [delta_relabel]

private def coordLeft (s : Fin 4) (p q : Four 8) (i : Fin 4) : Fin 8 :=
  if s = i then coord q i else coord p i

private lemma coordLeft_relabel (e : Equiv.Perm (Fin 8)) (s : Fin 4) (p q : Four 8) (i : Fin 4) :
    coordLeft s (relabel e p) (relabel e q) i = e (coordLeft s p q i) := by
  unfold coordLeft
  split <;> apply coord_relabel

private def qTerm (s : Fin 4) (p q : Four 8) (π : Fin 4 → Fin 4) (a : ℚ) : ℚ :=
  a * delta (coordLeft s p q 0) (coordLeft s q p (π 0)) *
      delta (coordLeft s p q 1) (coordLeft s q p (π 1)) *
      delta (coordLeft s p q 2) (coordLeft s q p (π 2)) *
      delta (coordLeft s p q 3) (coordLeft s q p (π 3))

private lemma q40_eq (s : Fin 4) (p q : Four 8) :
    appendixQ40At s p q =
      (permutationsWithCoefficients.map fun t => qTerm s p q t.1 t.2).sum := rfl

private lemma appendixJ_relabel (e : Equiv.Perm (Fin 8)) (p q : Four 8) :
    appendixJ (relabel e p) (relabel e q) = appendixJ p q := by
  change
    ((5 : ℚ) * delta ((e.prodCongr e) (p.1.1,p.2.1)) ((e.prodCongr e) (q.1.1,q.2.1)) -
      3 * delta ((e.prodCongr e) (p.1.1,p.2.1)) ((e.prodCongr e) (q.2.1,q.1.1))) *
    (18 * delta ((e.prodCongr e) (p.1.2,p.2.2)) ((e.prodCongr e) (q.1.2,q.2.2)) +
      37 * delta (e p.1.2) (e p.2.2) * delta (e q.1.2) (e q.2.2)) = _
  simp only [delta_relabel]
  rfl

private lemma q40_relabel (e : Equiv.Perm (Fin 8)) (s : Fin 4) (p q : Four 8) :
    appendixQ40At s (relabel e p) (relabel e q) = appendixQ40At s p q := by
  simp only [q40_eq, qTerm, coordLeft_relabel, delta_relabel]

theorem appendix_gram_relabel (e : Equiv.Perm (Fin 8)) (kind : Fin 3) (p q : Four 8) :
    appendixGram kind (relabel e p) (relabel e q) = appendixGram kind p q := by
  unfold appendixGram
  split
  · change 40 * appendixJ (relabel e p) (relabel e q) +
      appendixQ40At 1 (relabel e p) (relabel e q) = _
    simp only [appendixJ_relabel, q40_relabel]
    rfl
  · split
    · change 40 * appendixJ (relabel e p) (relabel e q) -
        appendixQ40At 1 (relabel e p) (relabel e q) = _
      simp only [appendixJ_relabel, q40_relabel]
      rfl
    · exact q40_relabel e 0 p q

private lemma phase_difference (s : Fin 4) (p q : Four 8) (j : Fin 8) :
    (∑ i : Fin 4, delta (coordLeft s p q i) j) -
      (∑ i : Fin 4, delta (coordLeft s q p i) j) = phase s q j - phase s p j := by
  fin_cases s <;>
    simp [Fin.sum_univ_succ, coordLeft, phase, coord, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

private lemma permutations_bijective (t : (Fin 4 → Fin 4) × ℚ)
    (ht : t ∈ permutationsWithCoefficients) : Function.Bijective t.1 := by
  simp only [permutationsWithCoefficients, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> subst t <;> decide

private lemma qTerm_support (s : Fin 4) (p q : Four 8) (π : Fin 4 → Fin 4)
    (a : ℚ) (hπ : Function.Bijective π) (hn : qTerm s p q π a ≠ 0) :
    phase s p = phase s q := by
  have he (i : Fin 4) : coordLeft s p q i = coordLeft s q p (π i) := by
    by_contra h
    fin_cases i <;> simp_all [qTerm, delta]
  funext j
  have hs := phase_difference s p q j
  simp_rw [he] at hs
  have hsum : (∑ i : Fin 4, (delta (coordLeft s q p (π i)) j : ℤ)) =
      ∑ i : Fin 4, delta (coordLeft s q p i) j :=
    Fintype.sum_equiv (Equiv.ofBijective π hπ) _ _ (fun i => rfl)
  rw [hsum, sub_self] at hs
  omega

private lemma sum_list_eq_zero {α R : Type*} [AddMonoid R] (xs : List α) (f : α → R)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), zero_add]

private lemma q40_off_phase (s : Fin 4) (p q : Four 8) (h : phase s p ≠ phase s q) :
    appendixQ40At s p q = 0 := by
  rw [q40_eq]
  apply sum_list_eq_zero
  intro t ht
  by_contra hn
  exact h (qTerm_support s p q t.1 t.2 (permutations_bijective t ht) hn)

private lemma appendixJ_off_phase (p q : Four 8) (h : phase 1 p ≠ phase 1 q) :
    appendixJ p q = 0 := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases q with ⟨⟨w,x⟩,⟨y,z⟩⟩
  by_contra hn
  change ((5 : ℚ) * delta (a,c) (w,y) - 3 * delta (a,c) (y,w)) *
      (18 * delta (b,d) (x,z) + 37 * delta b d * delta x z) ≠ 0 at hn
  have hL : (a = w ∧ c = y) ∨ (a = y ∧ c = w) := by
    by_contra h'
    obtain ⟨h₁,h₂⟩ := not_or.mp h'
    simp [delta, Prod.mk.injEq, h₁, h₂] at hn
  have hM : (b = x ∧ d = z) ∨ (b = d ∧ x = z) := by
    by_contra h'
    obtain ⟨h₁,h₂⟩ := not_or.mp h'
    simp only [delta, Prod.mk.injEq, h₁, ite_false, mul_zero, zero_add] at hn
    by_cases h₃ : b = d
    · simp [h₃, show x ≠ z from fun h₄ => h₂ ⟨h₃,h₄⟩] at hn
    · simp [h₃] at hn
  apply h
  funext j
  rcases hL with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hM with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [phase, coord] <;> ring

theorem appendix_gram_off_phase (kind : Fin 3) (p q : Four 8)
    (h : phase (appendixSite kind) p ≠ phase (appendixSite kind) q) :
    appendixGram kind p q = 0 := by
  fin_cases kind
  · change 40 * appendixJ p q + appendixQ40At 1 p q = 0
    simp [appendixJ_off_phase p q h, q40_off_phase 1 p q h]
  · change 40 * appendixJ p q - appendixQ40At 1 p q = 0
    simp [appendixJ_off_phase p q h, q40_off_phase 1 p q h]
  · exact q40_off_phase 0 p q h

open scoped MatrixOrder in
private theorem blockDiagonal_pos {κ : Type*} [Fintype κ] {ι : κ → Type*}
    [∀ x, Fintype (ι x)] [DecidableEq κ]
    (B : ∀ x, Square (ι x)) (hB : ∀ x, (B x).PosSemidef) :
    (blockDiagonal' B).PosSemidef := by
  classical
  have h (x : κ) : ∃ D : Square (ι x), B x = Dᴴ * D := by
    obtain ⟨D, hD, _, hDD⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
      (hB x).isHermitian (QuasispectrumRestricts.nnreal_of_nonneg (hB x).nonneg)
    have hD' : Dᴴ = D := hD.star_eq
    exact ⟨D, by rw [hD', hDD]⟩
  choose D hD using h
  have hB' : B = fun x => (D x)ᴴ * D x := funext hD
  rw [hB', blockDiagonal'_mul, ← blockDiagonal'_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

theorem pos_of_phase_blocks {ι κ : Type*} [Fintype ι] (M : Square ι) (f : ι → κ)
    (hoff : ∀ p q, f p ≠ f q → M p q = 0)
    (hblock : ∀ y : κ, (M.submatrix (fun p : {p // f p = y} => p.val)
                           (fun p : {p // f p = y} => p.val)).PosSemidef) :
    M.PosSemidef := by
  classical
  let f' : ι → Set.range f := fun x => ⟨f x, ⟨x, rfl⟩⟩
  letI : Fintype (Set.range f) := Fintype.ofFinite _
  let e := Equiv.sigmaFiberEquiv f'
  let B (y : Set.range f) : Square {x // f' x = y} :=
    M.submatrix Subtype.val Subtype.val
  have hB (y : Set.range f) : (B y).PosSemidef := by
    let map (x : {x // f' x = y}) : {x // f x = y.val} := ⟨x.val, congrArg Subtype.val x.property⟩
    exact (hblock y.val).submatrix map
  have h : M.submatrix e e = blockDiagonal' B := by
    ext ⟨a,x⟩ ⟨b,y⟩
    by_cases he : a = b
    · subst b
      rw [blockDiagonal'_apply_eq]
      rfl
    · rw [blockDiagonal'_apply_ne B x y he]
      apply hoff
      intro hxy
      have hx' : f x.val = a.val := congrArg Subtype.val x.property
      have hy' : f y.val = b.val := congrArg Subtype.val y.property
      exact he (Subtype.ext (hx'.symm.trans (hxy.trans hy')))
  exact (posSemidef_submatrix_equiv e).mp (h.symm ▸ blockDiagonal_pos B hB)

theorem appendix_pos_of_representatives
    (horbit : ∀ (kind : Fin 3) (p : Four 8), ∃ b : Fin 5, ∃ e : Equiv.Perm (Fin 8),
      phase (appendixSite kind) (relabel e p) =
        phase (appendixSite kind) (appendixRepresentative kind b))
    (hrep : ∀ (kind : Fin 3) (b : Fin 5),
      let f := phase (appendixSite kind)
      let r := appendixRepresentative kind b
      ((appendixGram kind).map (Rat.cast : ℚ → ℂ) |>.submatrix
          (fun x : {p // f p = f r} => x.val) (fun x : {p // f p = f r} => x.val)).PosSemidef)
    (kind : Fin 3) : ((appendixGram kind).map (Rat.cast : ℚ → ℂ)).PosSemidef := by
  let f := phase (appendixSite kind)
  let M := (appendixGram kind).map (Rat.cast : ℚ → ℂ)
  apply pos_of_phase_blocks M f
  · intro p q h
    change ((appendixGram kind p q : ℚ) : ℂ) = 0
    rw [appendix_gram_off_phase kind p q h, Rat.cast_zero]
  · intro y
    classical
    by_cases hn : Nonempty {p // f p = y}
    · obtain ⟨⟨p,hp⟩⟩ := hn
      obtain ⟨b,e,he⟩ := horbit kind p
      let g (x : {p // f p = y}) : {q // f q = f (appendixRepresentative kind b)} :=
        ⟨relabel e x.val, by
          funext j
          obtain ⟨i,rfl⟩ := e.surjective j
          change phase (appendixSite kind) (relabel e x.val) (e i) = _
          rw [phase_relabel]
          have hx : f x.val i = f p i := congrFun (x.property.trans hp.symm) i
          rw [show phase (appendixSite kind) x.val i = phase (appendixSite kind) p i from hx,
            ← phase_relabel e (appendixSite kind) p i]
          exact congrFun he (e i)⟩
      have hl := (hrep kind b).submatrix g
      convert hl using 1
      apply Matrix.ext
      intro i j
      change ((appendixGram kind i.val j.val : ℚ) : ℂ) =
        ((appendixGram kind (relabel e i.val) (relabel e j.val) : ℚ) : ℂ)
      rw [appendix_gram_relabel]
    · letI : IsEmpty {p // f p = y} := not_nonempty_iff.mp hn
      have h : M.submatrix (fun x : {p // f p = y} => x.val)
          (fun x : {p // f p = y} => x.val) = 0 := by
        ext p q
        exact isEmptyElim p
      rw [h]
      exact PosSemidef.zero

end WernerStage7
