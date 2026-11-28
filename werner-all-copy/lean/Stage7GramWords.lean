import Mathlib.LinearAlgebra.Matrix.Notation

namespace WernerStage7Blocks

abbrev Pair := Fin 8 × Fin 8
abbrev Four := Pair × Pair

def blockSize (b : Fin 5) : ℕ := (![22, 42, 1, 3, 6] : Fin 5 → ℕ) b

def representativeWords (b : Fin 5) : Array Four := match b.val with
  | 0 => #[((0, 0), (0, 0)), ((0, 1), (0, 1)), ((0, 1), (1, 0)), ((0, 2), (0, 2)), ((0, 2), (2, 0)), ((0, 3), (0, 3)), ((0, 3), (3, 0)), ((0, 4), (0, 4)), ((0, 4), (4, 0)), ((0, 5), (0, 5)), ((0, 5), (5, 0)), ((0, 6), (0, 6)), ((0, 6), (6, 0)), ((0, 7), (0, 7)), ((0, 7), (7, 0)), ((1, 1), (0, 0)), ((2, 2), (0, 0)), ((3, 3), (0, 0)), ((4, 4), (0, 0)), ((5, 5), (0, 0)), ((6, 6), (0, 0)), ((7, 7), (0, 0))]
  | 1 => #[((0, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (1, 2)), ((0, 2), (2, 1)), ((0, 3), (1, 3)), ((0, 3), (3, 1)), ((0, 4), (1, 4)), ((0, 4), (4, 1)), ((0, 5), (1, 5)), ((0, 5), (5, 1)), ((0, 6), (1, 6)), ((0, 6), (6, 1)), ((0, 7), (1, 7)), ((0, 7), (7, 1)), ((1, 0), (0, 0)), ((1, 1), (0, 1)), ((1, 1), (1, 0)), ((1, 2), (0, 2)), ((1, 2), (2, 0)), ((1, 3), (0, 3)), ((1, 3), (3, 0)), ((1, 4), (0, 4)), ((1, 4), (4, 0)), ((1, 5), (0, 5)), ((1, 5), (5, 0)), ((1, 6), (0, 6)), ((1, 6), (6, 0)), ((1, 7), (0, 7)), ((1, 7), (7, 0)), ((2, 2), (0, 1)), ((2, 2), (1, 0)), ((3, 3), (0, 1)), ((3, 3), (1, 0)), ((4, 4), (0, 1)), ((4, 4), (1, 0)), ((5, 5), (0, 1)), ((5, 5), (1, 0)), ((6, 6), (0, 1)), ((6, 6), (1, 0)), ((7, 7), (0, 1)), ((7, 7), (1, 0))]
  | 2 => #[((1, 0), (1, 1))]
  | 3 => #[((1, 0), (1, 2)), ((1, 0), (2, 1)), ((2, 0), (1, 1))]
  | 4 => #[((1, 0), (2, 3)), ((1, 0), (3, 2)), ((2, 0), (1, 3)), ((2, 0), (3, 1)), ((3, 0), (1, 2)), ((3, 0), (2, 1))]
  | _ => #[]

def flipInput (w : Four) : Four := ((w.1.2, w.1.1), w.2)

def repWord (kind : Fin 3) (b : Fin 5) (i : Fin (blockSize b)) : Four :=
  let w := (representativeWords b).getD i.val ((0, 0), (0, 0))
  if kind = 2 then flipInput w else w

def permutationSum (a0 a1 a2 a3 b0 b1 b2 b3 : Fin 8) : ℤ :=
    (if a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 then (88 : ℤ) else 0) +
    (if a0 == b0 && a1 == b1 && a2 == b3 && a3 == b2 then (77 : ℤ) else 0) +
    (if a0 == b0 && a1 == b2 && a2 == b1 && a3 == b3 then (16 : ℤ) else 0) +
    (if a0 == b0 && a1 == b2 && a2 == b3 && a3 == b1 then (24 : ℤ) else 0) +
    (if a0 == b0 && a1 == b3 && a2 == b1 && a3 == b2 then (24 : ℤ) else 0) +
    (if a0 == b0 && a1 == b3 && a2 == b2 && a3 == b1 then (16 : ℤ) else 0) +
    (if a0 == b1 && a1 == b0 && a2 == b2 && a3 == b3 then (380 : ℤ) else 0) +
    (if a0 == b1 && a1 == b0 && a2 == b3 && a3 == b2 then (40 : ℤ) else 0) +
    (if a0 == b1 && a1 == b2 && a2 == b0 && a3 == b3 then (-288 : ℤ) else 0) +
    (if a0 == b1 && a1 == b2 && a2 == b3 && a3 == b0 then (128 : ℤ) else 0) +
    (if a0 == b1 && a1 == b3 && a2 == b0 && a3 == b2 then (-525 : ℤ) else 0) +
    (if a0 == b1 && a1 == b3 && a2 == b2 && a3 == b0 then (760 : ℤ) else 0) +
    (if a0 == b2 && a1 == b0 && a2 == b1 && a3 == b3 then (-288 : ℤ) else 0) +
    (if a0 == b2 && a1 == b0 && a2 == b3 && a3 == b1 then (-525 : ℤ) else 0) +
    (if a0 == b2 && a1 == b1 && a2 == b0 && a3 == b3 then (884 : ℤ) else 0) +
    (if a0 == b2 && a1 == b1 && a2 == b3 && a3 == b0 then (-876 : ℤ) else 0) +
    (if a0 == b2 && a1 == b3 && a2 == b0 && a3 == b1 then (612 : ℤ) else 0) +
    (if a0 == b2 && a1 == b3 && a2 == b1 && a3 == b0 then (-756 : ℤ) else 0) +
    (if a0 == b3 && a1 == b0 && a2 == b1 && a3 == b2 then (128 : ℤ) else 0) +
    (if a0 == b3 && a1 == b0 && a2 == b2 && a3 == b1 then (760 : ℤ) else 0) +
    (if a0 == b3 && a1 == b1 && a2 == b0 && a3 == b2 then (-876 : ℤ) else 0) +
    (if a0 == b3 && a1 == b1 && a2 == b2 && a3 == b0 then (2060 : ℤ) else 0) +
    (if a0 == b3 && a1 == b2 && a2 == b0 && a3 == b1 then (-756 : ℤ) else 0) +
    (if a0 == b3 && a1 == b2 && a2 == b1 && a3 == b0 then (-172 : ℤ) else 0)

def q40 (r c : Four) : ℤ :=
  permutationSum r.1.1 c.1.2 r.2.1 r.2.2 c.1.1 r.1.2 c.2.1 c.2.2

def qt40 (r c : Four) : ℤ :=
  permutationSum c.1.1 r.1.2 r.2.1 r.2.2 r.1.1 c.1.2 c.2.1 c.2.2

def j40 (r c : Four) : ℤ :=
  40 * ((if r.1.1 = c.1.1 ∧ r.2.1 = c.2.1 then 5 else 0) -
    (if r.1.1 = c.2.1 ∧ r.2.1 = c.1.1 then 3 else 0)) *
    ((if r.1.2 = c.1.2 ∧ r.2.2 = c.2.2 then 18 else 0) +
    (if r.1.2 = r.2.2 ∧ c.1.2 = c.2.2 then 37 else 0))

def intGram (kind : Fin 3) (r c : Four) : ℤ :=
  if kind = 0 then j40 r c + q40 r c else
  if kind = 1 then j40 r c - q40 r c else qt40 r c

end WernerStage7Blocks
