import Proofs.Upper.PaidAlphabet.Segments
import Proofs.Upper.PaidAlphabet.Cost

/-! Induction removes at least one letter before any recursive use of the same stock tests. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {V : SelectionRule G A T} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)} {I : Entrances G A L}
    {Q : Stock d → List (Visit d L) → Prop}

theorem LettersQuery.raise (h : LettersQuery V I n μ R p q k Ω) (hk : k ≤ l) :
    LettersQuery V I n μ R p q l Ω :=
  fun a b x cs hv hn hx hp hu => (h a b x cs hv hn hx hp hu).raise hk

theorem Earlier.inside (h : Earlier V I n μ R p q k Ω) (hi : p ≤ i) (hj : j ≤ q) :
    Earlier V I n μ R i j k Ω :=
  fun Ω' hs a b x cs hv hn hx hp hu => (h Ω' hs a b x cs hv hn hx hp hu).inside hi hj

theorem letter_step (hc : SelectionTest V I μ) (hr : Monotone R)
    (he : ClassQuery V I Q n μ R p q e)
    (rule : RangeRule G A L T n K Q D) (hD : 1 ≤ D)
    (hK : Retention G A L T K) (hk : 1 ≤ K)
    (hΩ : Ω.Nonempty) (hs : Earlier V I n μ R p q k Ω)
    (hu : Uses Visit.letter Ω cs) (hv : Visits G A a b cs)
    (hn : cs.length ≤ n) (hx : I.allows x) (hp : Ledger.Paid T x (moves cs)) :
    Query V x a b cs μ R p q (max ((2*d+1)*blockCost d k e) k + 1) := by
  by_cases hf : Full Visit.letter Ω cs
  · obtain ⟨us,C,vs,rfl,hf',Ω',hlt,hu'⟩ := shortest hΩ hu hf
    rw [List.length_append,List.length_cons] at hn
    apply Query.branch (r:=C.last)
    · intro j _ hj ht
      apply Query.reserved_prefix hk hK hc hr hv hu hf' hp ht
      intro c ds h₁ h₂ hl hg hp'
      exact regular_ask hc hr (he.inside le_rfl hj) hΩ (hs.inside le_rfl hj) rule hD
        h₂ h₁ (by omega) hx hp' hg
    intro i hi _ ht
    obtain ⟨c,_,h₂⟩ := hv.divide
    have hp' : Ledger.Paid T x (moves (us++[C])++moves vs) := by
      rw [← moves_append,List.append_assoc,List.singleton_append]
      exact hp
    exact Query.after_failure hc hr hx hv ht hp
      ((hs Ω' hlt _ _ _ vs h₂.bounds.2.2 (by omega) (Entrances.through hx hv) hp'.last hu').inside hi le_rfl)
  obtain ⟨Ω',hlt,hu'⟩ := hu.smaller hf
  exact (hs Ω' hlt a b x cs hv hn hx hp hu').raise (by omega)

theorem query_letters (hc : SelectionTest V I μ) (hr : Monotone R)
    (he : ClassQuery V I Q n μ R p q e)
    (rule : RangeRule G A L T n K Q D) (hD : 1 ≤ D)
    (hK : Retention G A L T K) (hk : 1 ≤ K) (Ω : Finset (Letter d L)) :
    LettersQuery V I n μ R p q (testCost d e Ω.card) Ω := by
  induction Ω using Finset.strongInductionOn with
  | _ Ω ih =>
    have hs : Earlier V I n μ R p q (testBase d e ^ Ω.card) Ω := by
      intro Ω' h
      exact (ih Ω' h).raise
        (Nat.pow_le_pow_right (base_pos d e) (Finset.card_lt_card h))
    intro a b x cs hv hn hx hp hu
    by_cases hz : cs = []
    · subst cs
      cases hv
      exact Query.nil (fun _ hi => hp.start hi)
    obtain ⟨C,hC⟩ := List.exists_mem_of_ne_nil _ hz
    have hΩ : Ω.Nonempty := ⟨_,hu C hC⟩
    exact (letter_step hc hr he rule hD hK hk hΩ hs hu hv hn hx hp).raise
      (test_step (Finset.card_pos.mpr hΩ))

theorem letters (hc : VisitTest G A L μ) (hr : Monotone R)
    (he : OnClass G A T I Q n μ R p q e)
    (rule : RangeRule G A L T n K Q D) (hD : 1 ≤ D)
    (hK : Retention G A L T K) (hk : 1 ≤ K) (Ω : Finset (Letter d L)) :
    OnLetters G A T I n μ R p q (testCost d e Ω.card) Ω :=
  query_letters (immediate_test I T hc) hr he rule hD hK hk Ω

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
