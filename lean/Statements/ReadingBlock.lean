import Statements.ReadingSections
import Statements.SignedPool
import Statements.PlanarAsk

/-! The remaining choice after testing a repeated face. The prefix
with visits fs is one possible replacement. A request may use a
different replacement or keep parts of the original prefix. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P : ℕ}

structure Trial (G : List (Arc d)) (C : Chunk d) (H : Space d)
    (T S J : Finset (Fin d)) (a b i j k : ℕ)
    (x : Stock d) (cs ds es vs : List (Visit d P)) (Ω : Finset (Letter d P))
    (β γ τ : ℝ) : Prop where
  before : Visits G C a i cs
  supply : Visits G C i j ds
  payment : Visits G C j k es
  last : Visits G C k b vs
  uses : Uses Visit.letter Ω (cs++ds++es++vs)
  complete : Complete Visit.letter Ω T.card ds
  full : Greedy.Full Visit.letter Ω es
  final : Greedy.Full Visit.letter Ω vs
  left : LowFace (silentSpace H C.waiting) T S x β
  edge : LowFace (silentSpace H C.waiting) T S (x+(moves cs).sum) β
  middle : LowFace (silentSpace H C.waiting) T S (x+(moves (cs++ds)).sum) β
  right : LowFace (silentSpace H C.waiting) T S (x+(moves (cs++ds++es)).sum) β
  subset : J ⊆ S
  low : Ceiling J x (cs++ds++es++vs) γ
  high : Future (S \ J) (x+(moves (cs++ds++es)).sum) vs τ

structure Unplaced (G : List (Arc d)) (C : Chunk d) (H : Space d)
    (T S J : Finset (Fin d)) (a i : ℕ) (x : Stock d)
    (cs ds es vs fs : List (Visit d P)) (Ω : Finset (Letter d P))
    (m t r : List (Stock d)) : Prop where
  block : PaidBlock G C T S J a i x cs ds es vs fs m t r
  proper : rankOn (silentSpace H C.waiting) J < rankOn (silentSpace H C.waiting) S
  mixed : ¬ Ledger.OneSided T r
  absent : ¬ ∃ I ∈ Ω, Letter.admits I r.sum
  nonzero : r.sum ≠ 0

def OnTrial (P : ℕ) (G : List (Arc d)) (C : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (L M : ℕ) (A : ℝ) (s : ℕ → ℝ) :=
  ∀ a b i j k x cs (ds es vs : List (Visit d P)) Ω S J h,
    let u := cs++ds++es++vs
    h < d → Y0 (silentSpace H C.waiting) T L M A (s 0) x u →
    Ledger.Paid T x (moves u) →
    Trial G C H T S J a b i j k x cs ds es vs Ω (s 0) (s h) (s (h+1)) →
    ∃ fs m t r, PaidBlock G C T S J a i x cs ds es vs fs m t r

def OnUnplaced (P : ℕ) (G : List (Arc d)) (C : Chunk d) (H : Space d) (T : Finset (Fin d))
    (L M : ℕ) (A β : ℝ) (μ R : ℕ → ℕ) (p q e : ℕ) :=
  ∀ a b j k x cs (W : Visit d P) ds es vs Ω γ τ S J fs m t r,
    let u := cs++(W::ds)++es++vs
    β ≤ γ → γ ≤ τ → Y0 (silentSpace H C.waiting) T L M A β x u →
    PoolsAt G C u → Ledger.Paid T x (moves u) → AllRaised G C (R q) W.last →
    Trial G C H T S J a b W.first j k x cs (W::ds) es vs Ω β γ τ →
    Unplaced G C H T S J a W.first x cs (W::ds) es vs fs Ω m t r →
    Ask G C T x a b u μ R p q e

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
