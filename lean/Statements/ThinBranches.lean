import Statements.RouteOffsets
import Statements.ThinStore

/-! Without a prescribed level the next rank needs either small component
graphs or a bound on the number of bridges traversed. Neither bound
may depend on the height of the failed scan. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping

variable {d : ℕ}

def bridgeLimit (L : ℕ) :=
  let stride := (L + (2*(L*L)+1)*L + L)*L
  let radius := stride * stride
  L * (L*(radius*L)+(radius+1)*radius) + 1

def FewBridges (G w : List (Arc d)) (P : ℕ) :=
  ∃ bs : List (Arc d), bs.length + 1 ≤ bridgeLimit (d+P) ∧
    ∀ e ∈ w, ¬ReachControl G e.dst e.src → e ∈ bs

def LastData (Z : Journey d) (H : Space d) (P N : ℕ) :=
  Framed Z H N ∨ LocalBound Z P ∨ FewBridges Z.graph Z.word P

def LastReady (r P N : ℕ) : Chain d → Prop
  | .visit Z => Used Z N ∧ cycleRank Z.graph ≤ r ∧
      (cycleRank Z.graph = r → LastData Z (cycleSpace Z.graph) P N)
  | .bridge a b => ∀ i, ((b i : ℤ) - a i).natAbs ≤ N
  | .join s t => s.last = t.first ∧ LastReady r P N s ∧ LastReady r P N t

def ThinBranches : Prop :=
  ∃ c, ∀ {d r P U : ℕ} (F : Journey d) (H : Space d) (W : Finset (Fin d))
      (x : Config d) (w : List (Arc d)) (y : Config d),
    Chain.Ready P (.visit F) → cycleSpace F.graph ≤ H → dimension H = r+1 →
    Responsive W H → Subpiece F x w y → Thin F.graph W x w U →
    ∃ s : Chain d, LastReady r P (P + (U+1)*elementary c (d+P)) s ∧
      s.Represents F.graph x y ∧ s.size = 1

end VASS.Ordinary.Raw.Terminal.Outer
