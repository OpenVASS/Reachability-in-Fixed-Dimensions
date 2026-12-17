import Proofs.Upper.DeferredVisits.Query

/-! At most one outer test is needed for an isolated visit.
Its failure may leave a request for the preceding level. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}
    {I : Entrances G A L} {V : SelectionRule G A T}
    {Q : Stock d → List (Visit d L) → Prop} {m : List (Stock d)}

theorem end_eq (hv : Visits G A a b cs) (hw : Visits G A a c cs) : b = c := by
  induction cs generalizing a with
  | nil => cases hv; cases hw; rfl
  | cons C cs ih => exact ih hv.bounds.2.2 hw.bounds.2.2

theorem Query.failed (hc : SelectionTest V I μ) (hr : Monotone R)
    (hx : I.allows x) (h : Visits G A a (l+1) cs) (hl : l ≤ A.word.length) (hn : cs ≠ [])
    (hf : ¬AllRaised G A (R p) l) (hp : Ledger.Paid T x (moves cs)) :
    Query V x a (l+1) cs μ R p q 0 := by
  intro i j z hi _ hw
  rw [Nat.zero_add] at hw
  exact ⟨i,j,⟨le_rfl,le_rfl,hw⟩,SelectionRule.under_iff.mpr fun _ =>
    V.relax (hc.increasing (hr hi)) le_rfl
    (hc.failed h hl hn hf hx hp)⟩

theorem Query.after_failure (hc : SelectionTest V I μ) (hr : Monotone R)
    (hx : I.allows x) (h : Visits G A a b (us++C::vs)) (hf : ¬AllRaised G A (R p) C.last)
    (hp : Ledger.Paid T x (moves (us++C::vs)))
    (hs : Query V (x+(moves (us++[C])).sum) (C.last+1) b vs μ R p q k) :
    Query V x a b (us++C::vs) μ R p q k := by
  obtain ⟨c,h₁,h₂⟩ := h.divide
  obtain ⟨rfl,hv,hw⟩ := h₂.bounds
  have hu := h₁.append (Visits.cons hv (.nil _))
  have hp' : Ledger.Paid T x (moves (us++[C])++moves vs) := by
    rw [← moves_append,List.append_assoc,List.singleton_append]
    exact hp
  have h' := Query.failed (q:=q) hc hr hx hu hv.end_le (by simp) hf hp'.first
  simpa only [Nat.zero_add,List.append_assoc,List.singleton_append] using
    Query.append hc.increasing hr hu.le hw.le h' hs

theorem Query.isolated (hc : SelectionTest V I μ) (hr : Monotone R)
    (hx : I.allows x) (hv : Visits G A a b [C]) (hp : Ledger.Paid T x (moves [C])) :
    Query V x a b [C] μ R p q 1 := by
  obtain ⟨rfl,he,ht⟩ := hv.bounds
  have e := end_eq hv (.cons he (.nil _))
  subst b
  apply Query.branch (r:=C.last) (k:=0) (l:=0)
  · intro s _ _ hs i j z _ hj hw
    rw [Nat.zero_add] at hw
    have hs' : AllRaised G A (R j) C.last := fun l h => (hs l h).lower (hr hj)
    have hm : Ledger.Assigned Visit.letter Letter.generates [C] (pooled [C]) := hv.coarsens.2
    exact ⟨i,j,⟨le_rfl,le_rfl,hw⟩,SelectionRule.under_iff.mpr fun _ =>
      V.direct (Cover.pooled hv hs' hm (paid_coarsen hv.coarsens.1 hp)
      (hc.cap _) (hc.positive _) hv.coarsens.1.preserves)⟩
  intro s _ _ hs
  exact Query.failed hc hr hx hv he.end_le (by simp) hs hp

theorem Query.ask_cons (hc : SelectionTest V I μ) (hr : Monotone R)
    (hx : I.allows x) (h : Visits G A a b (C::vs)) (hp : Ledger.Paid T x (moves (C::vs)))
    (hs : Query V (x+C.moves.sum) (C.last+1) b vs μ R p q k) :
    Query V x a b (C::vs) μ R p q (1+k) := by
  obtain ⟨rfl,hv,hw⟩ := h.bounds
  have hh : Visits G A C.first (C.last+1) [C] := .cons hv (.nil _)
  have he : moves [C] = C.moves := by simp
  have hp' : Ledger.Paid T x (moves [C]) := by
    rw [moves_cons] at hp
    rw [he]
    exact hp.first
  have hs' : Query V (x+(moves [C]).sum) (C.last+1) b vs μ R p q k := by
    rwa [he]
  exact Query.append hc.increasing hr hh.le hw.le (Query.isolated hc hr hx hh hp') hs'

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
