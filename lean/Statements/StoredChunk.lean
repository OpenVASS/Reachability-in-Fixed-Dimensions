import Statements.InactiveRows

/-! An exact store followed by a restriction to the support of the run.
The projected ledger has the same silent space as the original one.
All selected sites are lifted with their original physical movements. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}

def Chunk.forget (f : ℕ → ℕ) (A : Chunk d) : Chunk d :=
  { A with
    start := ⟨f A.start.pc,A.start.stock⟩
    finish := ⟨f A.finish.pc,A.finish.stock⟩
    word := A.word.map (Travel.relabel f) }

def Site.forget (f : ℕ → ℕ) (Y : Site d) : Site d :=
  { Y with graph := Y.graph.map (Travel.relabel f), pc := f Y.pc }

/-- Two cycles at the same control cannot cancel all stored rows
unless each already restores every stored row. -/
def NoOpposite (G : List (Arc d)) (D : Finset (Fin d)) :=
  ∀ p u v, Walk G p u p → Walk G p v p → Restores D (u++v) → Restores D u

structure StoredChunk (G K : List (Arc d)) (f : ℕ → ℕ) (D : Finset (Fin d))
    (A C : Chunk d) : Prop extends ExactMap G K f D where
  supported : K ⊆ C.word
  forget : C.forget f = A
  alphabet : NoOpposite G D → ∀ Q, Outer.Alphabet G Q → Outer.Alphabet K Q

namespace Outer

/-- The parameter P bounds the size and the updates of the product,
while the letter parameter may be chosen independently when smaller. -/
def StoredLedger : Prop :=
  ∃ c e, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d)
      (D : Finset (Fin d)) (L s h U r : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H → A.Good G s h U →
    D ⊆ A.after → 2 ≤ r → rankOn H A.waiting ≤ r + rankOn H D + 1 →
    let P := storedSize d L s + L
    let V := silentSpace H D
    let W := working V A.waiting
    let E := elementary e (P+U)
    ∃ (K : List (Arc d)) (f : ℕ → ℕ) (C : Chunk d) (m : List (Stock d)),
      K.length ≤ storedSize d L s ∧ BoundUpdates K L ∧ StoredChunk G K f D A C ∧
      C.Good K s h U ∧ cycleSpace K ≤ V ∧ Responsive W V ∧
      rankOn V W + rankOn H D = rankOn H A.waiting ∧
      silentSpace V W = silentSpace H A.waiting ∧
      ActualLedger K V (C.keep W) E m ∧
      (∀ Q ≤ P, BoundUpdates K Q →
        VisitTest K (C.keep W) Q (fun B => selectionCost c r (d+1) (P+s+B))) ∧
      ∀ J M T, Payment K J (C.keep W) E M T m → Payment G J A E M T m

end Outer
end VASS.Ordinary.Raw.Terminal
