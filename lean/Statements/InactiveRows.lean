import Statements.ExactStores
import Statements.ActualLedger

/-! Dropping waiting rows which vanish on the cycle space is valid
after their nonnegativity floors have been prepared. The rows are
put back into the guard of every chosen site before using the plan. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}

structure InactiveRows (G : List (Arc d)) (x : Config d) (I : Finset (Fin d)) : Prop where
  floor : ∀ i ∈ I, Floor G x i
  zero : ∀ i ∈ I, ∀ v ∈ cycleSpace G, v i = 0

def Chunk.keep (A : Chunk d) (W : Finset (Fin d)) : Chunk d :=
  { A with waiting := W, after := A.after ∩ W }

def Site.guardRows (I : Finset (Fin d)) (Y : Site d) : Site d :=
  { Y with test := Y.test ∪ I, guard := Y.guard ∪ I }

noncomputable def working (H : Space d) (W : Finset (Fin d)) : Finset (Fin d) := by
  classical
  exact W.filter fun i => ∃ v ∈ H, v i ≠ 0

def InactiveSelection : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (L P s r : ℕ),
    d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G P → cycleSpace G ≤ H →
    Run G A.start A.word A.finish → G ⊆ A.word → (∀ i ∈ A.waiting, A.start.stock i ≤ s) →
    2 ≤ r → rankOn H A.waiting ≤ r+1 →
    let W := working H A.waiting
    VisitTest G (A.keep W) P (fun B => selectionCost c r (d+1) (L+s+B)) ∧
    (∀ a b m, OfferedList G A a b m → OfferedList G (A.keep W) a b m) ∧
    (∀ a b M T t, AtPeaks G (A.keep W) M T a b t →
      AtPeaks G A M T a b (t.map (Site.guardRows (A.waiting \ W))))

end VASS.Ordinary.Raw.Terminal
