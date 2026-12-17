import Statements.ThinStore

/-! On a successful scan, retain the middle on its precise support.
A proper joint span needs no assignments. The same two side
replacements may be used with a subsequent treated middle. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


def Middle.core (A : Middle d) : Journey d :=
  ⟨A.middle.dedup,A.middle,A.first,A.last⟩

structure Surround (F : Journey d) (A : Middle d) (H : Space d)
    (L M : ℕ) (s t : Chain d) : Prop where
  left : Child F H L M s
  right : Child F H L M t
  prefixPart : s.Represents F.graph F.start A.first
  suffixPart : t.Represents F.graph A.last F.finish
  compose : ∀ r : Chain d, r.Represents F.graph A.first A.last →
    s.last = r.first ∧ r.last = t.first ∧
      (s.join (r.join t)).Represents F.graph F.start F.finish

structure CoreData (F : Journey d) (A : Middle d) (H : Space d) (L : ℕ) : Prop where
  used : Used A.core L
  small : SmallSpace (cycleSpace A.core.graph) (L*L)
  sub : A.core.graph ⊆ F.graph
  space : cycleSpace A.core.graph ≤ H
  localSize : ∀ P, LocalBound F P → LocalBound A.core P
  level : Framed F H L → Framed A.core H (L+L*L)
  represents : (visit A.core).Represents F.graph A.first A.last

def SupportedMiddle : Prop :=
  ∃ a, ∀ {d : ℕ} (F : Journey d) (J V W : Finset (Fin d)) (H : Space d)
    (L U X Y : ℕ) (A : Middle d), d ≤ L → Used F L → cycleSpace F.graph ≤ H →
    Responsive J H → W ⊆ J → V ⊆ J → A.Cut F W V X Y U →
    let M := elementary a (L+U)
    CoreData F A H L ∧ ∃ s t, Surround F A H L M s t ∧
      (cycleSpace A.core.graph = H ∨ cycleRank A.core.graph < dimension H)

end VASS.Ordinary.Raw.Terminal
