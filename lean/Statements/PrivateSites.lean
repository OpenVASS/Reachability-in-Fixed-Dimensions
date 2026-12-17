import Statements.PrivatePeaks

/-! Labels for simultaneous return choices. A pair of equal labels
allows one joint pool at the last cut for any nonnegative linear
combination of the options between them, endpoints included. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

def OfferedAt (G : List (Arc d)) (A : Chunk d) (k : ℕ) (v : Stock d) :=
  ∃ x, Run G A.start (A.word.take k) x ∧ Offers G A.waiting x.pc (marking x) v

def PermitsMove (G : List (Arc d)) (A : Chunk d) (M T k : ℕ) (v : Stock d) :=
  ∃ Y, Permitted G A M T k Y ∧ Y.move = v

def privateCount (d L B : ℕ) := (L+1)*(B+2)^d

def PrivateSites : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (L s B r T n : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) → 2 ≤ r →
    n ≤ A.word.length →
    rankOn H A.waiting ≤ r + rankOn H
      (Unraised G A.waiting A.start.pc (marking A.start) B (A.word.take n)) →
    let X := selectionCost c r 1 (L+s+B)
    ∃ τ : ℕ → Fin (privateCount d L X), ∀ a b, a ≤ b → b ≤ n → τ a = τ b →
      ∀ v, Conic (fun v => ∃ k, a ≤ k ∧ k ≤ b ∧ OfferedAt G A k v) v →
        PermitsMove G A (routeCap d L X) T b v

end VASS.Ordinary.Raw.Terminal
