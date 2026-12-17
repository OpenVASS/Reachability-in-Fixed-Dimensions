import Proofs.Upper.PairAlerts.Good

/-! Test the first visit of a shortest complete suffix. Failure
disposes of the whole prefix through this visit and removes its letter.
On success only the zero-allowance obstructions can prevent selection. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n t p q k : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {D : Finset (Fin d)} {x y c : Stock d} {μ R : ℕ → ℕ}
  {cs ds us vs es : List (Visit d P)} {Ω Ω' : Finset (Letter d P)}

theorem ask_or_failure
    (ht : VisitTest G A P μ) (hm : Monotone R)
    (hd : rankOn (silentSpace H A.waiting) D ≤ 3)
    (hk : 1 ≤ K) (hl : G.length ≤ μ (R p)) (hv : BoundUpdates G (μ (R p)))
    (hg : cycleSpace G ≤ H) (hz : ∃ z ∈ silentSpace H A.waiting, Available D z)
    (hr : ∀ T ⊆ D, T.card = 2 → Retention G A P T K)
    (hn : N * pairCost d K L ≤ μ (R p))
    (hc : Visits G A a b cs) (ha : PoolsAt G A cs)
    (he : SpareWord (silentSpace H A.waiting) D t N x cs)
    (hu : Greedy.Uses Visit.letter Ω cs) (hp : Ledger.Paid D x (moves cs)) :
    Alphabet.Ask G A D x a b cs μ R p q (k+Ω.card) ∨
      RaisedFailure G A (silentSpace H A.waiting) D t L x cs b μ R p q k Ω := by
  induction Ω using Finset.strongInductionOn generalizing a x cs with
  | _ Ω ih =>
    by_cases hem : cs = []
    · subst cs
      cases hc
      exact .inl (Alphabet.Ask.nil fun _ hi => hp.start hi)
    obtain ⟨V,hV⟩ := List.exists_mem_of_ne_nil _ hem
    by_cases hfull : Greedy.Full Visit.letter Ω cs
    · obtain ⟨us,C,vs,rfl,hf,Ω',hs,hu'⟩ := Greedy.shortest ⟨_,hu _ hV⟩ hu hfull
      have hlt := Finset.card_lt_card hs
      obtain ⟨_,_,h₂⟩ := hc.divide
      have eq : us++C::vs = (us++[C])++vs := by simp
      have he' := spare_tail (eq ▸ he : SpareWord (silentSpace H A.waiting) D t N x
        ((us++[C])++vs))
      have hp' : Ledger.Paid D x (moves (us++[C])++moves vs) := by
        rw [← moves_append,← eq]
        exact hp
      have ha' : PoolsAt G A vs := ha.divide.2.drop
      rcases ih Ω' hs h₂.bounds.2.2 ha' he' hu' hp'.last with hs'|hbad
      · by_cases hy : ∀ j, p ≤ j → j ≤ q → AllRaised G A (R j) C.last →
            Alphabet.Ask G A D x a b (us++C::vs) μ R p j k
        · have h₀ := Alphabet.branch (l := k+Ω'.card) (r := C.last) hy
            (fun i hi _ hj => Alphabet.after_failure ht hm hc hj hp (hs'.inside hi le_rfl))
          exact .inl (h₀.raise (by omega))
        push Not at hy
        obtain ⟨j,hj,hj',hy,hno⟩ := hy
        right
        refine ⟨[],us,C,vs,Ω,a,j,rfl,Finset.Subset.refl _,hc,hu,hf,last_letter hf hs hu',
          hj,hj',hy,?_⟩
        rw [moves_nil,List.sum_nil,add_zero]
        exact ⟨Classical.byContradiction fun h => hno
          (after_raise ht hm hd hk hl hv hg hz hr hn hc ha he hu hf hp hy h),hno⟩
      rw [eq]
      exact .inr (hbad.widen hs.1).before
    obtain ⟨Ω',hs,hu'⟩ := hu.smaller hfull
    rcases ih Ω' hs hc ha he hu' hp with hs'|hbad
    · exact .inl (hs'.raise (Nat.add_le_add_left (Finset.card_lt_card hs).le k))
    exact .inr (hbad.widen hs.1)

end VASS.Ordinary.Raw.Terminal.Redemption
