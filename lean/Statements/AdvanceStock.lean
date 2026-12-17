import Statements.AdvanceRays
import Statements.OmitTests
import Statements.Upper

/-! Advancing stock on pooled words, WA Lemma 10. The estimate holds
at every old cut, simultaneously for all tested sites. It uses only
one copy of each section, with zero entrance on the new sections. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {M : ℕ} {J H : Type}
variable {E : ℕ}

def gainBound (k B : ℕ) := (B+2)^(k+1)

def CoversCuts (T : Finset (Fin d)) (E : ℕ) (x : Stock d) (p r : List (Stock d)) :=
  ∀ u, u <+: p → ∀ i ∈ T, x i + u.sum i ≤ E * (r.sum i + mass T x)

def AdvanceStock : Prop :=
  ∃ c, ∀ d n M : ℕ,
    let E := Ordinary.elementary c (d+n+M)
    2 ≤ E ∧ ∀ {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
      (T : Finset (Fin d)) (cs ds : List X) (x : Stock d) (p : List (Stock d)),
      SmallColumns C M → cs.length ≤ n → Greedy.Uses f S cs →
      Greedy.Complete f S T.card ds → Assigned f C cs p → Paid T x p →
      ∃ r t, Advance f C T 0 x cs ds p r t ∧ CoversCuts T E x p r

end VASS.Linear.Ledger
