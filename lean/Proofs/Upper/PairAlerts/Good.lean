import Proofs.Upper.PairAlerts.Cut

/-! A successful test on the first visit of the complete suffix
requires no further scale request if the earlier visits have no
obstruction at zero allowance. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n t p q k : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {D : Finset (Fin d)} {x y c : Stock d} {μ R : ℕ → ℕ}
  {cs ds us vs es : List (Visit d P)} {Ω Ω' : Finset (Letter d P)}

theorem fixed_request (ht : VisitTest G A P μ) (hr : Monotone R)
    (hs : Alphabet.Cover G A D x a b (μ (R p)) (R q) cs) :
    Alphabet.Ask G A D x a b cs μ R p q k := by
  intro i j z hi hj hw
  have h₀ := (Nat.add_le_add_left (Scan.width_mono d (Nat.le_add_left z k)) i).trans hw
  exact ⟨i,j,⟨le_rfl,le_rfl,h₀⟩,hs.weaken (ht.increasing (hr hi)) (hr hj)⟩

theorem after_raise
    (ht : VisitTest G A P μ) (hm : Monotone R)
    (hd : rankOn (silentSpace H A.waiting) D ≤ 3)
    (hk : 1 ≤ K) (hl : G.length ≤ μ (R p)) (hv : BoundUpdates G (μ (R p)))
    (hg : cycleSpace G ≤ H) (hz : ∃ z ∈ silentSpace H A.waiting, Available D z)
    (hr : ∀ T ⊆ D, T.card = 2 → Retention G A P T K)
    (hn : N * pairCost d K L ≤ μ (R p))
    (hc : Visits G A a b (us++C::vs)) (ha : PoolsAt G A (us++C::vs))
    (he : SpareWord (silentSpace H A.waiting) D t N x (us++C::vs))
    (hu : Greedy.Uses Visit.letter Ω (us++C::vs)) (hf : Greedy.Full Visit.letter Ω (C::vs))
    (hp : Ledger.Paid D x (moves (us++C::vs))) (hy : AllRaised G A (R q) C.last)
    (hs : ¬ Alerts (silentSpace H A.waiting) D t L 0 x us) :
    Alphabet.Ask G A D x a b (us++C::vs) μ R p q k := by
  have hu' : Greedy.Uses Visit.letter Ω us := fun V h => hu V (List.mem_append_left _ h)
  have h₀ := return_without_buffer (spare_prefix he) hd hk hl hv hg hz hr hc ha.divide.1
    hu' hf hy hp hn (ht.positive _) (ht.cap _)
  exact fixed_request ht hm (h₀.resolve_left hs)

end VASS.Ordinary.Raw.Terminal.Redemption
