import Proofs.Upper.PairSpare.Word

/-! In a complete suffix every letter can receive all residuals of
its earlier occurrences. Selection at an arbitrary height succeeds
with the stated allowance unless a particular visit has an obstruction. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n t : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R T : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

theorem choose_return
    (ht : SpareWord (silentSpace H A.waiting) D t N x us)
    (hα : 0 ≤ α) (hβ : α ≤ 1) (hd : rankOn (silentSpace H A.waiting) D ≤ 3)
    (hk : 1 ≤ K) (hl : G.length ≤ M) (hv : BoundUpdates G M)
    (hg : cycleSpace G ≤ H) (hz : ∃ z ∈ silentSpace H A.waiting, Available D z)
    (hr : ∀ T ⊆ D, T.card = 2 → Retention G A P T K)
    (hc : Visits G A a b (us++C::vs)) (ha : PoolsAt G A us)
    (hu : Greedy.Uses Visit.letter Ω us) (hf : Greedy.Full Visit.letter Ω (C::vs))
    (hy : AllRaised G A h C.last) (hp : Ledger.Paid D x (moves (us++C::vs)))
    (hn : N * pairCost d K L ≤ M) (hM : 0 < M) (hcap : P + visitCap d P P ≤ M) :
    Alerts (silentSpace H A.waiting) D t L α x us ∨
      ∃ c, Exposure D t (us.length*N) α x (moves us) c ∧
        Alphabet.Cover G A D (x+c) a b M h (us++C::vs) := by
  have hp' := hp
  rw [moves_append] at hp'
  rcases choose_word (L := L) ht hα hβ hd hz hp'.first with hh | ⟨c,hc',he⟩
  · exact .inl hh
  exact .inr ⟨c,he,return_prefix hc' hk hl hv hg hz hr hc ha hu hf hy hp hn hM hcap⟩

theorem return_without_buffer
    (ht : SpareWord (silentSpace H A.waiting) D t N x us)
    (hd : rankOn (silentSpace H A.waiting) D ≤ 3)
    (hk : 1 ≤ K) (hl : G.length ≤ M) (hv : BoundUpdates G M)
    (hg : cycleSpace G ≤ H) (hz : ∃ z ∈ silentSpace H A.waiting, Available D z)
    (hr : ∀ T ⊆ D, T.card = 2 → Retention G A P T K)
    (hc : Visits G A a b (us++C::vs)) (ha : PoolsAt G A us)
    (hu : Greedy.Uses Visit.letter Ω us) (hf : Greedy.Full Visit.letter Ω (C::vs))
    (hy : AllRaised G A h C.last) (hp : Ledger.Paid D x (moves (us++C::vs)))
    (hn : N * pairCost d K L ≤ M) (hM : 0 < M) (hcap : P + visitCap d P P ≤ M) :
    Alerts (silentSpace H A.waiting) D t L 0 x us ∨
      Alphabet.Cover G A D x a b M h (us++C::vs) := by
  rcases choose_return ht le_rfl zero_le_one hd hk hl hv hg hz hr hc ha hu hf hy hp hn hM hcap
    with hh | ⟨c,he,hs⟩
  · exact .inl hh
  rw [he.none,add_zero] at hs
  exact .inr hs

end VASS.Ordinary.Raw.Terminal.Redemption
