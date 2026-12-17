import Proofs.Upper.PairAlerts.Induction

/-! With no exceptional piece one test per letter suffices. More generally
the additional cost for the raised branch is paid once, independently
of the number of pieces and visits. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n t p q k : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {D : Finset (Fin d)} {x y c : Stock d} {μ R : ℕ → ℕ}
  {cs ds us vs es : List (Visit d P)} {Ω Ω' : Finset (Letter d P)}

theorem ask_without_alerts
    (ht : VisitTest G A P μ) (hm : Monotone R)
    (hd : rankOn (silentSpace H A.waiting) D ≤ 3)
    (hk : 1 ≤ K) (hl : G.length ≤ μ (R p)) (hv : BoundUpdates G (μ (R p)))
    (hg : cycleSpace G ≤ H) (hz : ∃ z ∈ silentSpace H A.waiting, Available D z)
    (hr : ∀ T ⊆ D, T.card = 2 → Retention G A P T K)
    (hn : N * pairCost d K L ≤ μ (R p))
    (hc : Visits G A a b cs) (ha : PoolsAt G A cs)
    (he : SpareWord (silentSpace H A.waiting) D t N x cs)
    (hu : Greedy.Uses Visit.letter Ω cs) (hp : Ledger.Paid D x (moves cs))
    (hs : ¬ Alerts (silentSpace H A.waiting) D t L 0 x cs) :
    Alphabet.Ask G A D x a b cs μ R p q Ω.card := by
  rcases ask_or_failure (q := q) (k := 0) ht hm hd hk hl hv hg hz hr hn hc ha he hu hp with h|h
  · simpa only [Nat.zero_add] using h
  exact (hs h.alerts).elim

theorem ask_with_alerts
    (ht : VisitTest G A P μ) (hm : Monotone R)
    (hd : rankOn (silentSpace H A.waiting) D ≤ 3)
    (hk : 1 ≤ K) (hl : G.length ≤ μ (R p)) (hv : BoundUpdates G (μ (R p)))
    (hg : cycleSpace G ≤ H) (hz : ∃ z ∈ silentSpace H A.waiting, Available D z)
    (hr : ∀ T ⊆ D, T.card = 2 → Retention G A P T K)
    (hn : N * pairCost d K L ≤ μ (R p))
    (hc : Visits G A a b cs) (ha : PoolsAt G A cs)
    (he : SpareWord (silentSpace H A.waiting) D t N x cs)
    (hu : Greedy.Uses Visit.letter Ω cs) (hp : Ledger.Paid D x (moves cs))
    (solve : ∀ es us (C : Visit d P) vs Ω' i j, cs = es ++ (us ++ C::vs) → Ω' ⊆ Ω →
      Visits G A i b (us++C::vs) → PoolsAt G A (us++C::vs) →
      Greedy.Uses Visit.letter Ω' (us++C::vs) → Greedy.Full Visit.letter Ω' (C::vs) →
      (∀ V ∈ vs, V.letter ≠ C.letter) → p ≤ j → j ≤ q → AllRaised G A (R j) C.last →
      let y := x+(moves es).sum
      SpareWord (silentSpace H A.waiting) D t N y (us++C::vs) →
      Ledger.Paid D y (moves (us++C::vs)) →
      Alerts (silentSpace H A.waiting) D t L 0 y us →
      Alphabet.Ask G A D y i b (us++C::vs) μ R p j k) :
    Alphabet.Ask G A D x a b cs μ R p q (k+Ω.card) := by
  rcases ask_or_failure (q := q) (k := k) ht hm hd hk hl hv hg hz hr hn hc ha he hu hp with h|h
  · exact h
  obtain ⟨es,us,C,vs,U,i,j,hc',hu',hv',hs,hf,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exfalso
  apply h₆
  rw [hc'] at ha he hp
  rw [moves_append] at hp
  exact solve es us C vs U i j hc' hu' hv' ha.divide.2 hs hf h₁ h₂ h₃ h₄
    (spare_tail he) hp.last h₅

end VASS.Ordinary.Raw.Terminal.Redemption
