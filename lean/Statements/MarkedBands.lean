import Statements.MarkSchedule
import Statements.AdvanceSupport

/-! A gap records the letters it contains and all upper threshold tests
met by its entries. The data are fixed before any scale test is made. -/

namespace VASS.Linear.Greedy.Marks

abbrev Profile (d : ℕ) (I : Type) := Finset I × Finset (Fin d × Fin (d+1))

variable {d : ℕ} {X A I : Type}

noncomputable def profile (f : X → I) (r : X → Fin d → ℝ) (s : ℕ → ℝ)
    (w : List X) : Profile d I := by
  classical
  exact ((w.map f).toFinset,Finset.univ.filter
    (fun z : Fin d × Fin (d+1) => ∃ x ∈ w, s z.2.val < r x z.1))

def Begins (mark : X → Finset A) (a : A) (w : List X) :=
  ∃ x t, w = x::t ∧ a ∈ mark x

structure Band (r : X → Fin d → ℝ) (s : ℕ → ℝ) (S J : Finset (Fin d))
    (h : ℕ) (w v : List X) : Prop where
  index : h < d
  subset : J ⊆ S
  low : ∀ x ∈ w, ∀ i ∈ J, r x i ≤ s h
  high : ∀ i ∈ S \ J, ∃ x ∈ v, s (h+1) < r x i

def MarkedBands : Prop :=
  ∀ {d : ℕ} {X A I : Type} (mark : X → Finset A) (a : A)
      (f : X → I) (r : X → Fin d → ℝ) (s : ℕ → ℝ) (S : Finset (Fin d)) (k : ℕ)
      (gs hs : List (List X)) (B : Finset (Profile d I)),
    Monotone s → S.card < d → Marked mark a (gs++hs) →
    Uses (profile f r s) B (gs++hs) → Blocks (profile f r s) B (k+1+2) hs →
    ∃ ds es vs Ω h J, hs.flatten = ds++es++vs ∧
      Begins mark a (gs++hs).flatten ∧ Begins mark a ds ∧ Begins mark a es ∧
      Begins mark a vs ∧ Uses f Ω (gs++hs).flatten ∧ Complete f Ω (k+1) ds ∧
      Full f Ω es ∧ Full f Ω vs ∧ Band r s S J h (gs++hs).flatten vs

end VASS.Linear.Greedy.Marks
