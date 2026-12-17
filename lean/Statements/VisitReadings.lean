import Statements.MarkedBands
import Statements.MarkedAsk
import Statements.RangeStock
import Statements.LowFace

/-! Labels record both boundaries of each visit before any decision
is taken. Low-face marks are defined using the actual opening stock. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

structure View (d P : ℕ) where
  item : Visit d P
  entry : Stock d

variable {d P : ℕ}

def View.char (V : View d P) := V.item.letter

noncomputable def View.read (V : View d P) (i : Fin d) :=
  max (V.entry i) ((V.entry+V.item.moves.sum) i)

noncomputable def View.faces (K : Space d) (T : Finset (Fin d)) (β : ℝ)
    (V : View d P) : Finset (Finset (Fin d)) := by
  classical
  exact Finset.univ.filter (fun S => LowFace K T S V.entry β)

def Recorded (x : Stock d) (w : List (View d P)) :=
  ∀ u V t, w = u++V::t → V.entry = x+(moves (u.map View.item)).sum

def SupportWord (K : Space d) (T S : Finset (Fin d)) (β : ℝ)
    (s : ℕ → ℝ) (k : ℕ) (x : Stock d)
    (us ds es vs : List (Visit d P)) : Prop :=
  ∃ Ω : Finset (Letter d P), ∃ h J,
    h < d ∧ J ⊆ S ∧
    Uses Visit.letter Ω (us++ds++es++vs) ∧
    Complete Visit.letter Ω k ds ∧ Full Visit.letter Ω es ∧ Full Visit.letter Ω vs ∧
    LowFace K T S x β ∧ LowFace K T S (x+(moves us).sum) β ∧
    LowFace K T S (x+(moves (us++ds)).sum) β ∧
    LowFace K T S (x+(moves (us++ds++es)).sum) β ∧
    Ceiling J x (us++ds++es++vs) (s h) ∧
    Future (S \ J) (x+(moves (us++ds++es)).sum) vs (s (h+1))

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
