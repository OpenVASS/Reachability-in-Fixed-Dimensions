import Statements.FrameDrop
import Statements.RunBand

/-! The two failed sides of a scan. Each side stays in a single
smaller space. Known entrance levels are propagated, and the
same projection works at arbitrary replacement markings. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


def Responsive (J : Finset (Fin d)) (H : Space d) :=
  ∀ i ∈ J, Active H (Eliminate.unit i)

def Subpiece (F : Journey d) (x : Config d) (w : List (Arc d)) (y : Config d) :=
  ∃ u v, F.word = u ++ w ++ v ∧ Run F.graph F.start u x ∧
    Run F.graph x w y ∧ Run F.graph y v F.finish

def Child (F : Journey d) (H : Space d) (L M : ℕ) : Chain d → Prop
  | .bridge a b => a = b
  | .visit Z => ∃ K, K ≤ H ∧ dimension K + 1 = dimension H ∧ Used Z M ∧
      cycleSpace Z.graph ≤ K ∧ (Framed F H L → Framed Z K M)
  | .join .. => False

def ThinStore : Prop :=
  ∃ a, ∀ {d : ℕ} (F : Journey d) (J : Finset (Fin d)) (H : Space d)
    (L U : ℕ), d ≤ L → Used F L → cycleSpace F.graph ≤ H → Responsive J H →
    let M := elementary a (L+U)
    (∀ x w y, Subpiece F x w y → Thin F.graph J x w U →
      ∃ s, Child F H L M s ∧ s.Represents F.graph x y) ∧
    (Divided F J U → ∃ s t, Child F H L M s ∧ Child F H L M t ∧ s.last = t.first ∧
      (s.join t).Represents F.graph F.start F.finish)

end VASS.Ordinary.Raw.Terminal
