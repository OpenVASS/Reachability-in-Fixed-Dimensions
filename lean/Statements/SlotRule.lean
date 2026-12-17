import Statements.Mixed

/-! The three outcomes for an ordinary visit. A weak price can yield
many components, all in one smaller subspace and embedded into the
original graph. The mixed case instead has a bounded number of
components, with full inactive floors at the next rank. -/

namespace VASS.Ordinary.Raw

variable {d : ℕ}

structure PricedRoute (J K : Journey d) (f : Row d) (L M Q : ℕ) : Prop where
  reduced : Reduced J K L M
  sign : CycleNonnegative J.graph f
  active : ∃ c, SimpleCycle J.graph c ∧ 0 < cost f c
  product : K.graph ⊆ Store.product J.graph f Q
  support : K.graph ⊆ K.word
  projection : K.word.map (Store.project Q) = J.word
  path : ∃ js bs, ComponentRoute K.graph K.start K.word K.finish js bs ∧
    ∀ A ∈ js, Embedded J.graph Q A ∧ A.graph ⊆ A.word

def SlotRule : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L T : ℕ),
    d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
    J.instanceOf.stronglyConnected → Run J.graph J.start J.word J.finish → Paid J →
    let B := elementary c L
    let M := (T+1)*B
    (∃ P, Sheet.Describes P J B T) ∨ (∃ K, PreparedRoute J K L M B) ∨
      ∃ K, ∃ f : Row d, ∃ Q, (∀ i, (f i).natAbs ≤ B) ∧ Q ≤ M ∧ PricedRoute J K f L M Q

end VASS.Ordinary.Raw
