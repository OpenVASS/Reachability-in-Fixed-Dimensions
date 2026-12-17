import Statements.SiteNesting

/-! WA C.2–C.8. The sites on the root of an interval are
the sites with no internal cut. Splitting when all other sites
have a cut finds the next level without dividing a descendant. -/

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v w : Span} {t a b j n h p : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}
  {K : Type} {B : Finset K} {date : K → ℕ}

namespace Layout

def split (G : Layout O) (U : Finset O) (t : ℕ) := ∀ i ∈ U, G.cut i t

noncomputable def roots (G : Layout O) (s : Span) (U : Finset O) :=
  U.filter fun i => s.whole (G.cut i)

noncomputable def rest (G : Layout O) (s : Span) (U : Finset O) :=
  U.filter fun i => ¬ s.whole (G.cut i)

abbrev Key (s : Span) (O : Type) := O × Fin (s.hi+1)

noncomputable def key (G : Layout O) (s : Span) (t : ℕ) (i : O) : Key s O :=
  (i,⟨min (label (G.cut i) t) s.hi,Nat.lt_succ_of_le (min_le_right _ _)⟩)

noncomputable def path [DecidableEq O] (G : Layout O) (s : Span) (U : Finset O) (t : ℕ) :=
  U.image (G.key s t)

end Layout

def SiteForest : Prop :=
  ∀ {O : Type} [DecidableEq O] (G : Layout O) (s : Span) (U : Finset O),
    G.Nested s U →
    (∀ r ∈ s.parts (G.split U), U.Nonempty → (G.roots r U).Nonempty) ∧
    (∑ r ∈ s.parts (G.split U), G.sum r U) = G.sum s U ∧
    (∀ h, G.Depth s U (h+1) → (G.roots s U).Nonempty → (G.rest s U).Nonempty →
      ∀ r ∈ s.parts (G.split (G.rest s U)), G.Depth r U h) ∧
    ∀ {K : Type} (B : Finset K) (date : K → ℕ) (p : ℕ), U.card < p →
      (∀ a ∈ B, date a ∈ s.times) →
      Linear.Tree.Shape p (fun a => G.path s U (date a)) p ∅ B

end VASS.Ordinary.Travel.Pricing
