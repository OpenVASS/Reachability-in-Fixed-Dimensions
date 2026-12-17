import Statements.PaidAlphabet
import Proofs.Upper.DeferredVisits.Reserve
import Proofs.Upper.PaidVisits.Failure
import Proofs.Upper.CompleteSections.Theorem

/-! Alternate intervals on smaller alphabets with single exceptional visits. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)} {I : Entrances G A L}

theorem ask_cons (hc : VisitTest G A L μ) (hr : Monotone R)
    (h : Visits G A a b (C::vs)) (hp : Ledger.Paid T x (moves (C::vs)))
    (hs : Ask G A T (x+C.moves.sum) (C.last+1) b vs μ R p q k) :
    Ask G A T x a b (C::vs) μ R p q (1+k) :=
  Query.ask_cons (immediate_test (unrestricted G A L) T hc) hr trivial h hp hs

variable {V : SelectionRule G A T}

def LettersQuery (V : SelectionRule G A T) (I : Entrances G A L) (n : ℕ)
    (μ R : ℕ → ℕ) (p q k : ℕ) (Ω : Finset (Letter d L)) :=
  ∀ (a b : ℕ) (x : Stock d) (cs : List (Visit d L)),
    Visits G A a b cs → cs.length ≤ n → I.allows x → Ledger.Paid T x (moves cs) →
    Uses Visit.letter Ω cs → Query V x a b cs μ R p q k

def Earlier (V : SelectionRule G A T) (I : Entrances G A L) (n : ℕ)
    (μ R : ℕ → ℕ) (p q k : ℕ) (Ω : Finset (Letter d L)) :=
  ∀ Ω', Ω' ⊂ Ω → LettersQuery V I n μ R p q k Ω'

theorem Entrances.after (hx : I.allows x) (hv : Visits G A a b cs) :
    I.allows (x+(moves cs).sum) := by
  induction hv generalizing x with
  | nil => simpa using hx
  | @cons C b cs h _ ih =>
    rw [moves_cons,List.sum_append,← add_assoc]
    exact ih (I.step x hx C h)

theorem Entrances.through (hx : I.allows x) (hv : Visits G A a b (us++C::vs)) :
    I.allows (x+(moves (us++[C])).sum) := by
  obtain ⟨c,h₁,h₂⟩ := hv.divide
  obtain ⟨rfl,h₃,_⟩ := h₂.bounds
  exact Entrances.after hx (h₁.append (.cons h₃ (.nil _)))

theorem fragments (hc : SelectionTest V I μ) (hr : Monotone R)
    (he : Earlier V I n μ R p q k Ω) (hf : Fragments Visit.letter Ω t cs)
    (hv : Visits G A a b cs) (hn : cs.length ≤ n) (hx : I.allows x) (hp : Ledger.Paid T x (moves cs)) :
    Query V x a b cs μ R p q (fragmentCost k t) := by
  induction hf generalizing a x with
  | @last us hs =>
    obtain ⟨Ω',hlt,hu⟩ := hs
    simpa [fragmentCost] using he Ω' hlt a b x us hv hn hx hp hu
  | @cons us C vs t hs _ ih =>
    obtain ⟨c,h₁,h₂⟩ := hv.divide
    obtain ⟨Ω',hlt,hu⟩ := hs
    rw [moves_append] at hp
    rw [List.length_append,List.length_cons] at hn
    have h₃ := he Ω' hlt a c x us h₁ (by omega) hx hp.first hu
    have hp' := hp.last
    rw [moves_cons] at hp'
    have hx' := I.step _ (Entrances.after hx h₁) C h₂.bounds.2.1
    have h₄ := ih h₂.bounds.2.2 (by omega) hx' hp'.last
    have h₅ := Query.ask_cons hc hr (Entrances.after hx h₁) h₂ hp.last h₄
    have h₆ := Query.append hc.increasing hr h₁.le h₂.le h₃ h₅
    exact h₆.raise (by unfold fragmentCost; rw [Nat.succ_mul (t+1)]; omega)

theorem fragment_mono (h : t ≤ d) : fragmentCost k t ≤ fragmentCost k d :=
  Nat.add_le_add (Nat.mul_le_mul_right k (Nat.succ_le_succ h)) h

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
