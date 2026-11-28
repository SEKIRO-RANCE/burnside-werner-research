import Challenge

open scoped BigOperators

namespace WernerStage7

variable {d : ℕ}

structure RationalWitness (d : ℕ) where
  v : Pair d → ℚ
  y : Pair d → ℚ
  z : Pair d → ℚ

def RationalWitness.w (s : RationalWitness d) (p : Pair d) : ℚ := delta p.1 p.2 - s.v p

def RationalWitness.vector (s : RationalWitness d) : Pair d → ℂ := fun p => s.v p

def RationalWitness.test (s : RationalWitness d) : Pair d ⊕ Pair d → ℂ :=
  Sum.elim (fun p => s.y p) (fun p => s.z p)

def entryCoefficient (L R : Pair d → ℚ) (i j : Pair d) (n : Fin 4) : ℚ :=
  ![if i = j then (∑ s, L s * R s) else 0,
    if i.2 = j.2 then -(∑ s : Fin d, L (j.1,s) * R (i.1,s)) else 0,
    if i.1 = j.1 then (∑ s : Fin d, L (s,i.2) * R (s,j.2)) else 0,
    -(L (j.1,i.2) * R (i.1,j.2))] n

def RationalWitness.coefficientRow (s : RationalWitness d) (n : Fin 4) (i₀ : Fin d) : ℚ :=
  ∑ i₁ : Fin d, ∑ j : Pair d,
    (s.y (i₀,i₁) * entryCoefficient s.w s.w (i₀,i₁) j n * s.y j +
    s.y (i₀,i₁) * entryCoefficient s.v s.w (i₀,i₁) j n * s.z j +
    s.z (i₀,i₁) * entryCoefficient s.w s.v (i₀,i₁) j n * s.y j +
    s.z (i₀,i₁) * entryCoefficient s.v s.v (i₀,i₁) j n * s.z j)

def RationalWitness.coefficient (s : RationalWitness d) (n : Fin 4) : ℚ :=
  ∑ i, s.coefficientRow n i

end WernerStage7
