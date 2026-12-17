import Statements.StoredPools
import Statements.ProjectedStack

/-! The labels used by LC in a bounded prefix. They are attached
to noninitial cuts, numbered by the edge just completed. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B U M p q n : ℕ} {G H w u v r c t : List (Arc d)} {x y z : Config d}
    {W F : Finset (Fin d)} {cs : List (List (Arc d))} {f : ℕ → ℕ}

def StoredLabels : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (W F : Finset (Fin d)) (x y : Config d)
    (w : List (Arc d)) (cs : List (List (Arc d))) (M V L r B : ℕ),
    Run G x w y → ∀ h : Closing G W x w cs M V, G.length ≤ L → BoundUpdates G L →
    F ⊆ W → r ≤ w.length → Below F (marking x) (w.take r) B →
    let D := storedSize d L B
    ∃ τ : Fin w.length → Fin (D + 1), ∀ u v, u < v → v.val < r → τ u = τ v →
      ∃ z, Run G x (w.take (v.val+1)) z ∧
        ∀ k, u < k → k ≤ v →
          Committed G W F z.pc (marking z) (visitCap d D L)
            (liftRow (effect (cs.get ⟨k.val,k.isLt.trans_le h.count.ge⟩)))

end VASS.Ordinary.Raw.Terminal
