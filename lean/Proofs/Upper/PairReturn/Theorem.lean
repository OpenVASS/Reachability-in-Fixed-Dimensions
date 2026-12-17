import Proofs.Upper.PairReturn.Suffix

/-! One suffix serves every visit in the prefix. The rank-one
and two-coordinate selections use the given height and make no
additional request on the scale interval. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s t : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

theorem return_prefix
    (ht : PairWord (silentSpace H A.waiting) D L N x us c)
    (hk : 1 ≤ K) (hl : G.length ≤ M) (hv : BoundUpdates G M)
    (hg : cycleSpace G ≤ H) (hz : ∃ z ∈ silentSpace H A.waiting, Available D z)
    (hr : ∀ T ⊆ D, T.card = 2 → Retention G A P T K)
    (hc : Visits G A a b (us++C::vs)) (ha : PoolsAt G A us)
    (hu : Greedy.Uses Visit.letter Ω us) (hf : Greedy.Full Visit.letter Ω (C::vs))
    (hy : AllRaised G A h C.last) (hp : Ledger.Paid D x (moves (us++C::vs)))
    (hn : N * pairCost d K L ≤ M) (hM : 0 < M) (hcap : P + visitCap d P P ≤ M) :
    Alphabet.Cover G A D (x+c) a b M h (us++C::vs) := by
  obtain ⟨i,h₁,h₂⟩ := hc.divide
  obtain ⟨rfl,_,_⟩ := h₂.bounds
  rw [moves_append] at hp
  obtain ⟨w,es,r,hw,hw',hm,he,hq,hb⟩ :=
    ht.pick (h := h) hk hl hv hg hz hr h₁ ha hp.first hn
  exact settle_prefix hM hcap hw hw' hm he hq ht.nonneg hb h₂ hu hf hy hp.last

theorem return_at_opening
    (ht : PairWord (silentSpace H A.waiting) D L N (x-c) us c)
    (hk : 1 ≤ K) (hl : G.length ≤ M) (hv : BoundUpdates G M)
    (hg : cycleSpace G ≤ H) (hz : ∃ z ∈ silentSpace H A.waiting, Available D z)
    (hr : ∀ T ⊆ D, T.card = 2 → Retention G A P T K)
    (hc : Visits G A a b (us++C::vs)) (ha : PoolsAt G A us)
    (hu : Greedy.Uses Visit.letter Ω us) (hf : Greedy.Full Visit.letter Ω (C::vs))
    (hy : AllRaised G A h C.last)
    (hp : ∀ u, u <+: moves (us++C::vs) → ∀ i ∈ D, c i ≤ x i + u.sum i)
    (hn : N * pairCost d K L ≤ M) (hM : 0 < M) (hcap : P + visitCap d P P ≤ M) :
    Alphabet.Cover G A D x a b M h (us++C::vs) := by
  have hp' : Ledger.Paid D (x-c) (moves (us++C::vs)) := by
    intro u hu i hi
    rw [Pi.sub_apply]
    linarith only [hp _ hu i hi]
  simpa only [sub_add_cancel] using return_prefix ht hk hl hv hg hz hr hc ha hu hf hy hp' hn hM hcap

end VASS.Ordinary.Raw.Terminal.Redemption
