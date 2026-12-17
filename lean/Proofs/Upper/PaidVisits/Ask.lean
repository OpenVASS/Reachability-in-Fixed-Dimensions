import Proofs.Upper.DeferredVisits.Query
import Proofs.Upper.PaidVisits.Cover
import Proofs.Upper.FreeSelection.Theorem

/-! Requests on consecutive subwords add their test counts. An adaptive test spends one additional unit. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}

theorem Ask.request (h : Ask G A T x a b cs μ R p q k) :
    Scales.Request d p q k (fun i j => Cover G A T x a b (μ (R i)) (R j) cs) := h

theorem Ask.raise (h : Ask G A T x a b cs μ R p q k) (hk : k ≤ n) :
    Ask G A T x a b cs μ R p q n :=
  h.request.map hk fun _ _ he => he

theorem Ask.inside (h : Ask G A T x a b cs μ R p q k) (hi : p ≤ i) (hj : j ≤ q) :
    Ask G A T x a b cs μ R i j k :=
  fun _ _ _ ha hb hw => h _ _ _ (hi.trans ha) (hb.trans hj) hw

theorem Ask.nil (hp : ∀ i ∈ T, 0 ≤ x i) :
    Ask G A T x a a ([] : List (Visit d L)) μ R p q k := by
  intro i j z _ _ hw
  exact ⟨i,j,⟨le_rfl,le_rfl,(Nat.add_le_add_left
    (Scan.width_mono d (Nat.le_add_left ..)) _).trans hw⟩,Cover.nil hp⟩

theorem Ask.append (hm : Monotone μ) (hr : Monotone R) (ha : a ≤ b) (hb : b ≤ c)
    (hu : Ask G A T x a b cs μ R p q k)
    (hv : Ask G A T (x+(moves cs).sum) b c ds μ R p q l) :
    Ask G A T x a c (cs++ds) μ R p q (k+l) := by
  have hs := hu.request.pair hv.request (fun hi hj h => h.weaken (hm (hr hi)) (hr hj))
  exact hs.map le_rfl fun _ _ h => h.1.append h.2 ha hb

theorem branch {r : ℕ}
    (yes : ∀ j, p ≤ j → j ≤ q → AllRaised G A (R j) r →
      Ask G A T x a b cs μ R p j k)
    (no : ∀ i, p ≤ i → i ≤ q → ¬AllRaised G A (R i) r →
      Ask G A T x a b cs μ R i q l) :
    Ask G A T x a b cs μ R p q (max k l+1) :=
  Query.branch (V := immediate G A T) (r := r) yes no

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
