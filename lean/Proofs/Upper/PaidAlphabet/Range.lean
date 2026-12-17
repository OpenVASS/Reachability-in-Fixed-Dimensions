import Proofs.Upper.PaidAlphabet.Supply

/-! A successful test at the first supply visit settles the entire suffix. A failed test uses only the earlier schedule for that suffix. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {V : SelectionRule G A T} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)} {I : Entrances G A L}
    {Q : Stock d → List (Visit d L) → Prop}

def Ready {d L : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (Q : Stock d → List (Visit d L) → Prop) (a : ℕ)
    (x : Stock d) (cs vs : List (Visit d L)) :=
  Q x cs ∨
    ∀ (bs us ds : List (Visit d L)) (Ω : Finset (Letter d L)),
      cs = bs++us++ds → Uses Visit.letter Ω (cs++vs) → Greedy.Complete Visit.letter Ω T.card us →
      Full Visit.letter Ω ds → SupplyFor G A T Q a x bs us ds vs

theorem one_range (hc : SelectionTest V I μ) (hr : Monotone R)
    (he : ClassQuery V I Q n μ R p q e) (hΩ : Ω.Nonempty)
    (hs : Earlier V I n μ R p q k Ω) (hu : Uses Visit.letter Ω (cs++vs))
    (hv : Visits G A a b cs) (hw : Visits G A b c vs)
    (hn : cs.length ≤ n) (hx : I.allows x) (hp : Ledger.Paid T x (moves cs))
    (h : Ready G A T Q a x cs vs)
    (ht : Query V (x+(moves cs).sum) b c vs μ R p q l) :
    Query V x a c (cs++vs) μ R p q (fragmentCost k d+e+1+l) := by
  have hd : T.card ≤ d := (Finset.card_le_univ T).trans (by simp)
  rcases h with easy|supply
  · have hh := he a b x cs hv hn hx hp easy
    exact (Query.append hc.increasing hr hv.le hw.le hh ht).raise (by omega)
  have hu' := hu.subset (List.subset_append_left _ _)
  rcases complete_sections Visit.letter Ω cs T.card hΩ hu' with
    ⟨t,h₀,hf⟩|⟨bs,C,ds,rfl,hb,hf⟩
  · have hh := (fragments hc hr hs hf hv hn hx hp).raise (fragment_mono (h₀.trans hd))
    exact (Query.append hc.increasing hr hv.le hw.le hh ht).raise (by omega)
  have htest : Query V x a c ((bs++C::ds)++vs) μ R p q
      (max e (fragmentCost k d+l)+1) := by
    apply Query.branch (r:=C.last)
    · intro j _ hj hj'
      apply supply_blocks hc hr (he.inside le_rfl hj) (hv.append hw)
        (by rw [List.length_append] at hn; omega) hb _ hx hj'
      intro us es eq hu₀ he₀
      exact supply bs us es Ω (by rw [List.append_assoc,←eq]) hu hu₀ he₀
    intro i hi _ hi'
    obtain ⟨u,h₁,h₂⟩ := hv.divide
    have hp' : Ledger.Paid T x (moves (bs++[C])++moves ds) := by
      rw [← moves_append,List.append_assoc,List.singleton_append]
      exact hp
    have hu₀ := fragments hc hr hs hf h₂.bounds.2.2
      (by rw [List.length_append,List.length_cons] at hn; omega) (Entrances.through hx hv) hp'.last
    have hf' := Query.after_failure hc hr hx hv hi' hp
      ((hu₀.raise (fragment_mono hd)).inside hi le_rfl)
    exact Query.append hc.increasing hr hv.le hw.le hf' (ht.inside hi le_rfl)
  exact htest.raise (by omega)

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
