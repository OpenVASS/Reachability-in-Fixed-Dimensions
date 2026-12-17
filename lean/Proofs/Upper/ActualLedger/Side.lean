import Proofs.Upper.ActualLedger.Chunk

/-! A whole side needs ordinary selection on the earlier chunks and at most
one extra payment request at the end. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Scales

theorem paid_each (hh : HardPayment d r) (b : ℕ) :
    ∃ c g, ∀ (G : List (Arc d)) (H : Space d) (J W : Finset (Fin d))
      (x y : Config d) (w : List (Arc d)) (t : List (Chunk d))
      (L P n U : ℕ) (R : ℕ → ℕ) (p q k : ℕ),
      d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L →
      cycleSpace G ≤ H → dimension H ≤ r+4 → Supported J H → Responsive J H →
      Sweep G (R p) (R q) U W x w y t → Fresh.Along G x w H L →
      Directions H J (elementary b (L+R p)) t → Alphabet G P →
      2 ≤ r → Monotone R → d+P+1 ≤ k → per_chunk d g n P ≤ k →
      Each G J t (selectionCost c r k (L+R p+U)) (Scales.budget c r k L R) R p q
        (per_chunk d g n P) := by
  obtain ⟨a,g,ha⟩ := last_request hh b
  obtain ⟨c,hc,ht⟩ := late_or_request a
  refine ⟨c,g,?_⟩
  intro G H J W x y w t L P n U R p q k hd hp hd' hp' hl hv hg hH hj hw hs hu hm ht' hr hR h₀ h₁ C hC
  rcases ht G H J W x y w t L P _ U R p q r (d+P+1) hd' hl hv hg hH hw hs hu hm ht'
      hr (by omega) hR C hC with ⟨_,h,_⟩ | h
  · apply (ha G H J C n L P U R p q k hd hp hd' hp' hl hv hg hj hw hr hR h₁ h).map le_rfl
    intro i j h
    exact h.relax (selectionCost.mono hc le_rfl le_rfl le_rfl)
      (selectionCost.mono hc le_rfl le_rfl le_rfl) le_rfl
  apply h.map (show StockPath.contactCost d ≤ per_chunk d g n P by unfold per_chunk; omega)
  intro i j h
  exact h.relax (selectionCost.mono le_rfl le_rfl h₀ le_rfl)
    (selectionCost.mono le_rfl le_rfl h₀ le_rfl) le_rfl

end VASS.Ordinary.Raw.Terminal.Outer
