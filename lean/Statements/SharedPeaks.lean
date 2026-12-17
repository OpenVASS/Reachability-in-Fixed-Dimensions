import Statements.LicensedStops

/-! Sharing the comparison among simultaneous proposals. At any
cut a circuit may use the peaks obtained up to that cut. It
must preserve or increase every other waiting counter. A peak
inside a circuit suffices even if it restores the counter. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

inductive Raised (G : List (Arc d)) (W : Finset (Fin d)) (p : ℕ) (α : Row d) (T : ℕ) :
    List (Arc d) → Fin d → Prop
  | peak {u i} : Reaches α u i T → Raised G W p α T u i
  | edge {u i e} : Raised G W p α T u i → Raised G W p α T (u ++ [e]) i
  | circuit {u v F q i} : Walk G p u q → Walk G q v q →
      Legal F (α + effect u) v → (∀ j ∈ F, 0 ≤ effect v j) →
      (∀ j ∈ W \ F, Raised G W p α T u j) →
      (0 < effect v i ∨ Reaches (α + effect u) v i T) → Raised G W p α T u i

def Permitted (G : List (Arc d)) (A : Chunk d) (M T k : ℕ) (Y : Site d) :=
  Y.Ready M ∧ Y.graph ⊆ G ∧ Y.test = A.waiting ∧
  (∃ z, Run G A.start (A.word.take k) z ∧ Y.pc = z.pc ∧ Y.old = marking z) ∧
  ∀ i ∈ A.waiting \ Y.guard,
    Raised G A.waiting A.start.pc (marking A.start) T (A.word.take k) i

/-- Positions are cuts, numbered from zero and allowed to coincide. -/
inductive AtPeaks (G : List (Arc d)) (A : Chunk d) (M T : ℕ) :
    ℕ → ℕ → List (Site d) → Prop
  | nil {l r} : l ≤ r → AtPeaks G A M T l r []
  | cons {l r k Y t} : l ≤ k → k ≤ r → Permitted G A M T k Y →
      AtPeaks G A M T k r t → AtPeaks G A M T l r (Y::t)

def SharedPeaks : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (s h U M T : ℕ)
    (t : List (Site d)), A.Good G s h U → T ≤ h →
    AtPeaks G A M T 0 A.word.length t → Licensed G A M T t

end VASS.Ordinary.Raw.Terminal
