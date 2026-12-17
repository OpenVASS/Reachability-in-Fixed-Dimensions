import Statements.VisitSlices
import Statements.QuietPayment

/-! The alphabet induction with a separate interpretation of an
answer. This permits lower-level calls to share a later choice of
heights. The number of outer tests sees only the visit alphabet. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L : ℕ} {G : List (Arc d)} {A : Chunk d} {T : Finset (Fin d)}

/-- An answer on [a,b) has n visit allowances, local bound M and
peak height h. It can use any encompassing closed interval of cuts. -/
structure SelectionRule (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) where
  answer : Stock d → ℕ → ℕ → ℕ → ℕ → ℕ → List (Stock d) → Prop
  direct : ∀ {x a b n M h m},
    (∀ i j, i ≤ a → b ≤ j+1 → i ≤ j → Service G A T x i j M h (n*M) m) →
    answer x a b n M h m
  relax : ∀ {x a b n M h M' h' m}, M ≤ M' → h' ≤ h →
    answer x a b n M h m → answer x a b n M' h' m
  append : ∀ {x a b c n l M h m t}, a ≤ b → b ≤ c →
    answer x a b n M h m → answer (x+m.sum) b c l M h t →
    answer x a c (n+l) M h (m++t)
  allowed : Option (Stock d → Prop) := none
  transfer : ∀ {x a b n M h m t}, Preserves m t →
    (∀ v ∈ t, allowed.getD (fun _ => True) v) →
    answer x a b n M h t → answer x a b n M h m

/-- When a movement restriction is supplied the letter proof must
ensure it for every admission, including any contribution of a
pooled suffix, and keep the original pools at every cut. With unrestricted movements no premise is added. -/
def SelectionRule.Accepts (V : SelectionRule G A T) (cs : List (Visit d L)) :=
  (V.allowed ≠ none → PoolsAt G A cs) ∧
  ∀ F ∈ cs, ∀ v, F.letter.admits v → V.allowed.getD (fun _ => True) v

def SelectionRule.Under (V : SelectionRule G A T) (cs : List (Visit d L)) (P : Prop) :=
  match V.allowed with
  | none => P
  | some _ => V.Accepts cs → P

structure SelectionTest (V : SelectionRule G A T) (I : Entrances G A L) (μ : ℕ → ℕ) : Prop where
  increasing : Monotone μ
  cap : ∀ B, L + visitCap d L L ≤ μ B
  positive : ∀ B, 1 ≤ μ B
  failed : ∀ {B h a l x} {cs : List (Visit d L)}, Visits G A a (l+1) cs →
    l ≤ A.word.length → cs ≠ [] → ¬AllRaised G A B l → I.allows x →
    Ledger.Paid T x (moves cs) →
    V.answer x a (l+1) cs.length (μ B) h (moves cs)

def Query (V : SelectionRule G A T) (x : Stock d) (a b : ℕ) (cs : List (Visit d L))
    (μ R : ℕ → ℕ) (p q k : ℕ) :=
  ∀ i j z, p ≤ i → j ≤ q → i + Scan.width d (k+z) ≤ j →
    ∃ u v, WindowLeft d i j z u v ∧
      V.Under cs (V.answer x a b cs.length (μ (R u)) (R v) (moves cs))

/-- In a quiet interval the answer may defer the whole payment to
the next level without another outer test. -/
def DeferredVisits : Prop :=
  ∃ c, ∀ {d L : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (V : SelectionRule G A T) (I : Entrances G A L) (n K : ℕ) (μ R : ℕ → ℕ) (p q : ℕ),
    SelectionTest V I μ → Monotone R → 1 ≤ K → Retention G A L T K →
    (∀ a b x (cs : List (Visit d L)), Visits G A a b cs → cs.length ≤ n →
      I.allows x → Ledger.Paid T x (moves cs) → Quiet T n K (ratio c d L n K) x cs →
      V.Under cs (V.answer x a b cs.length (μ (R p)) (R q) (moves cs))) →
    ∀ a b x (cs : List (Visit d L)), Visits G A a b cs → cs.length ≤ n →
      I.allows x → Ledger.Paid T x (moves cs) →
      Query V x a b cs μ R p q (testCost d 0 (Fintype.card (Letter d L)))

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
