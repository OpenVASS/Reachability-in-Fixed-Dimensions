import Statements.PaidVisits
import Proofs.Upper.StockService.Basic
import Proofs.Upper.RetainStock.Theorem

/-! Assemble half-open paid intervals at their old boundary values. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}

theorem Cover.weaken {M' h' : ℕ} (h₀ : Cover G A T x a b M h cs)
    (hm : M ≤ M') (ht : h' ≤ h) : Cover G A T x a b M' h' cs :=
  fun i j ha hb hij => (h₀ i j ha hb hij).relax hm ht (Nat.mul_le_mul_left _ hm)

theorem Cover.append (hc : Cover G A T x a b M h cs)
    (hd : Cover G A T (x+(moves cs).sum) b c M h ds) (hab : a ≤ b) (hbc : b ≤ c) :
    Cover G A T x a c M h (cs++ds) := by
  intro i j ha he hij
  let z := min b j
  have hs := hc i z ha (by unfold z; omega) (by unfold z; omega)
  have ht := hd z j (min_le_left ..) he (min_le_right ..)
  rw [List.length_append,Nat.add_mul,moves_append]
  exact hs.append ht

theorem Cover.nil (hx : ∀ i ∈ T, 0 ≤ x i) :
    Cover G A T x a a M h ([] : List (Visit d L)) :=
  fun _ _ _ _ hij => Service.nil hij hx

theorem Cover.transfer (h : Cover G A T x a b M k cs) (hl : ds.length = cs.length)
    (hc : Preserves (moves ds) (moves cs)) :
    Cover G A T x a b M k ds := by
  intro i j ha hb hij
  obtain ⟨t,ht,hn,he,hp⟩ := h i j ha hb hij
  rw [hl]
  exact ⟨t,ht,hn,hc.trans he,hp⟩

theorem Cover.pooled {m : List (Stock d)} (hv : Visits G A a b (C::cs))
    (ht : AllRaised G A h C.last) (hm : Ledger.Assigned Visit.letter Letter.generates (C::cs) m)
    (hp : Ledger.Paid T x m) (hh : L + visitCap d L L ≤ M) (hM : 1 ≤ M)
    (hc : Preserves (moves (C::cs)) m) : Cover G A T x a b M h (C::cs) := by
  obtain ⟨rfl,_,_⟩ := hv.bounds
  obtain ⟨t,hs,he⟩ := visit_pools G A h b C cs hv ht m hm
  intro i j hi hj _
  refine ⟨t,(hs.sub hi (by omega)).relax hh le_rfl,?_,?_⟩
  · rw [← List.length_map (f:=Site.move),he,← (List.Forall₂.length_eq hm)]
    exact Nat.le_mul_of_pos_right _ hM
  rw [he]
  exact ⟨hc,hp⟩

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
