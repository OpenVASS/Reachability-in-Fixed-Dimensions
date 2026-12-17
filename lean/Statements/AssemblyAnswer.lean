import Statements.Assembled

/-! The three outcomes of simultaneous correction at the chain.
Local gap and level readings are identical, even in the presence
of a large inhomogeneous base. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

noncomputable section

variable {d h l r N M S T Q D P R W : ℕ}

structure SideData.Solution (B : SideData d) (a : Stocking d) (y : B.Y → ℕ)
    (z : Stocking d) : Prop where
  marked : ∀ k ∈ B.mark, 1 ≤ a k
  strict : ∀ j, 1 ≤ read (B.test j) (Sum.elim a y)
  final : ∀ k, (z k : ℤ) = a k + read (B.add k) y

namespace Assembly

open scoped Classical

variable (A : Assembly d h)

def boundary (l : ℕ) : Bool → Fin (l+1)
  | false => 0
  | true => Fin.last l

structure Assignment (u m : A.X → ℕ) (K R S Q T : ℕ) : Prop where
  answer : Answer A.system A.original u m (envelope K) R S T Q
  old : ∀ j, (A.gap j).Same (combine T u m ∘ A.gapVar j)
  levels : ∀ i k,
    read ((A.slot i).level k) (combine T u m ∘ A.port i false) -
    read ((A.slot i).level k) (combine T u m ∘ A.port i true) =
    read ((A.slot i).level k) (A.original ∘ A.port i false) -
    read ((A.slot i).level k) (A.original ∘ A.port i true)
  base : ∀ i b k, ((combine T u m (A.port i b k) : ℤ) - (T : ℤ)*m (A.port i b k)).natAbs ≤ Q
  part : ∀ i, ∃ n z, Inner (A.visits i) m (combine T u m) T S Q n z ∧
    ∀ b, (A.side i b).Solution (m ∘ A.port i b) (m ∘ A.privateVar i b)
      (z (boundary (A.size i) b))

def exterior (R K : ℕ) := Family.exteriorBound
  (Fintype.card A.X) (Fintype.card A.Rows) (Fintype.card A.Marks) (coeff K) (rhs R K)

def Choice : Prop :=
  ∀ {d h : ℕ} (A : Assembly d h) (K R P W S Q T : ℕ) n z E,
    A.Size K R → A.Local → A.Data n z E → 256*envelope K*envelope K ≤ P →
    Scale P R W S Q T →
    (∃ i b k, k ∈ (A.side i b).mark ∧ (A.original (A.port i b k) : ℝ) ≤ A.exterior R K) ∨
    (∃ u m, A.Assignment u m K R S Q T) ∨
    ∃ i, A.system.prices n z (rhs R K) E (coeff K) i

end Assembly
end
end VASS.Ordinary.Raw.Terminal
