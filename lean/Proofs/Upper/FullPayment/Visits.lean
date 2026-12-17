import Proofs.Upper.FullPayment.Theorem
import Proofs.Upper.PaidVisits.Failure

/-! Remove visits at the front of a paid interval until its first
visit crosses a genuinely undecided threshold in a full projection.
The continuation receives the actual prefix and its exact stock. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}


variable {H : Space d} {P r s : ℕ}

/-- A low prefix of the chunk admits every requested visit interval
ending there. This does not charge any scale test. -/
theorem low_ask :
    ∃ c, ∀ {d L : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (P s r : ℕ),
      d ≤ P → G.length ≤ P → BoundUpdates G P → cycleSpace G ≤ H →
      Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) →
      2 ≤ r → rankOn H A.waiting ≤ r+1 →
      ∀ (T : Finset (Fin d)) (x : Stock d) (a l : ℕ) (cs : List (Visit d L))
        (μ R : ℕ → ℕ) (p q : ℕ),
        Monotone μ → Monotone R → selectionCost c r (d+1) (P+s) ≤ μ (R p) →
        Visits G A a (l+1) cs → l ≤ A.word.length → cs ≠ [] →
        ¬FullRoute G H A l → Ledger.Paid T x (moves cs) →
        Ask G A T x a (l+1) cs μ R p q 0 := by
  obtain ⟨c,hc⟩ := local_failed
  refine ⟨c,?_⟩
  intro d L G H A P s r hd hl hv hg hw hs hr hR T x a l cs μ R p q hμ hm hM h he hn hf hp i j z hi _ hz
  rw [Nat.zero_add] at hz
  refine ⟨i,j,⟨le_rfl,le_rfl,hz⟩,?_⟩
  have ha := h.nonnil hn
  have hu := h.source ha
  rw [Nat.add_sub_cancel] at hu
  obtain ⟨K,hK,hk⟩ := route_low hg hR hf
  obtain ⟨t,ht,ht',htc⟩ := hc G A P s 0 r (R j) l hd hl hv hw hs hr he
    ⟨K,hK,fun Z hZ => (hk Z hZ).trans (Nat.le_add_right ..)⟩ a l (by omega) le_rfl _ hu
  intro u v hu hv _
  have hm' := hM.trans (hμ (hm hi))
  exact ⟨t,(ht.sub hu (by omega)).relax hm' le_rfl,
    (ht'.trans hm').trans (Nat.le_mul_of_pos_left _ (List.length_pos_of_ne_nil hn)),
    htc.preserves,paid_coarsen htc hp⟩

theorem raised_ask (hc : VisitTest G A L μ) (hr : Monotone R)
    (hv : Visits G A a b (C::cs)) (hp : Ledger.Paid T x (moves (C::cs)))
    (he : AllRaised G A (R q) C.last) :
    Ask G A T x a b (C::cs) μ R p q k := by
  intro i j z _ hj hz
  have h : AllRaised G A (R j) C.last := fun _ hl => (he _ hl).lower (hr hj)
  have h' := hv.coarsens
  exact ⟨i,j,⟨le_rfl,le_rfl,(Nat.add_le_add_left
    (Scan.width_mono d (Nat.le_add_left ..)) _).trans hz⟩,
    Cover.pooled hv h h'.2 (paid_coarsen h'.1 hp) (hc.cap _) (hc.positive _) h'.1.preserves⟩

theorem ask_core (hc : VisitTest G A L μ) (hr : Monotone R)
    (low : ∀ (y : Stock d) (D : Visit d L), D.Valid G A → ¬FullRoute G H A D.last →
      Ledger.Paid T y (moves [D]) → Ask G A T y D.first (D.last+1) [D] μ R p q 0)
    (hv : Visits G A a b cs) (hp : Ledger.Paid T x (moves cs))
    (next : ∀ us C vs, cs = us ++ C::vs → Visits G A a C.first us →
      Visits G A C.first b (C::vs) → Ledger.Paid T (x+(moves us).sum) (moves (C::vs)) →
      FullRoute G H A C.last → AllRaised G A (R p) C.last → ¬AllRaised G A (R q) C.last →
      Ask G A T (x+(moves us).sum) C.first b (C::vs) μ R p q k) :
    Ask G A T x a b cs μ R p q k := by
  induction cs generalizing x a with
  | nil =>
    cases hv
    exact Ask.nil (fun _ h => hp.start h)
  | cons C cs ih =>
    obtain ⟨rfl,he,ht⟩ := hv.bounds
    by_cases hq : AllRaised G A (R q) C.last
    · exact raised_ask hc hr hv hp hq
    have hh : Ledger.Paid T x (moves [C] ++ moves cs) := by
      rw [← moves_append,List.singleton_append]
      exact hp
    have step (h : Ask G A T x C.first (C.last+1) [C] μ R p q 0) :
        Ask G A T x C.first b (C::cs) μ R p q k := by
      have hs : Visits G A C.first (C.last+1) [C] := .cons he (.nil _)
      have h' : Ask G A T (x+(moves [C]).sum) (C.last+1) b cs μ R p q k := by
        apply ih ht hh.last
        intro us D vs e hu hv' hp' hf hr' hn
        have ee : C::cs = [C]++us++D::vs := by rw [List.append_assoc,e,List.singleton_append]
        have he' : x+(moves ([C]++us)).sum = x+(moves [C]).sum+(moves us).sum := by
          rw [moves_append,List.sum_append,add_assoc]
        rw [← he'] at hp' ⊢
        exact next _ _ _ ee (hs.append hu) hv' hp' hf hr' hn
      simpa only [Nat.zero_add,List.singleton_append] using
        Ask.append hc.increasing hr hs.le ht.le h h'
    by_cases h : AllRaised G A (R p) C.last
    · by_cases hf : FullRoute G H A C.last
      · have hu : x + (moves ([] : List (Visit d L))).sum = x := by simp [moves]
        have hp' : Ledger.Paid T (x+(moves ([] : List (Visit d L))).sum) (moves (C::cs)) :=
          hu.symm ▸ hp
        have h' := next [] C cs rfl (.nil _) hv hp' hf h hq
        rwa [hu] at h'
      exact step (low _ _ he hf hh.first)
    exact step (failed hc hr (.cons he (.nil _)) he.end_le (by simp) h hh.first)

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
