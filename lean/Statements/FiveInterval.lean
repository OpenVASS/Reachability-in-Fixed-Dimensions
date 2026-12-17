import Statements.MixedOffers
import Statements.OuterNative
import Statements.OuterCost

/-! Four-dimensional children of either type of rank-five parent.
The count only uses the entry bound P. A visit is split into
components later, after its rank is below four. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear Linear.Ordered Linear.Grouping

noncomputable section

variable {d : ℕ}

def quota (d P : ℕ) := 2*(P+1)+2 + Outer.branches d P

def Trim (F : Journey d) (P N : ℕ) :=
  ∃ s : Chain d, Outer.NativeReady 4 N s ∧ s.Represents F.graph F.start F.finish ∧
    Chain.above 4 s ≤ quota d P ∧ s.size ≤ N

def Compatible (F : Journey d) (H : Space d) (L P l B : ℕ) :=
  (F.graph.length ≤ P ∧ l ≤ P+1) ∨
  (Framed F H L ∧ Positive H ∧ LocalBound F P ∧ B ≤ P)

/-- The affine level is needed only when the number of visits
can exceed the entering local bound. -/
def FiveInterval : Prop :=
  ∃ b, ∀ {d L U P : ℕ} (F : Journey d) (H : Space d) (J : Finset (Fin d)),
    d ≤ L → P ≤ L → Used F L → cycleSpace F.graph ≤ H → dimension H = 5 → Responsive J H →
    (Divided F J U → Trim F P (elementary b (L+U))) ∧
    ∀ (A : Middle d) (W V : Finset (Fin d)) (X h : ℕ),
      W ⊆ J → V ⊆ J → A.Cut F W V X h U →
      (cycleSpace A.core.graph ≠ H → Trim F P (elementary b (L+U))) ∧
      ∀ {l B E s K : ℕ} (T : Track d l),
        cycleSpace A.core.graph = H → l ≤ L+1 → B ≤ L → Compatible F H L P l B →
        T.Realizes F.graph A.first A.middle A.last H B → Charge F H T E s K →
        Trim F P (elementary b (L+U+K+E))

end
end VASS.Ordinary.Raw.Terminal.Mixed
