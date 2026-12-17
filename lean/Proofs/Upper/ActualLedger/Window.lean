import Proofs.Upper.ActualLedger.Side

/-! Pack the two side requests into one common window and absorb the endpoint error. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Scales

theorem sweep_window (a : ℕ) :
    ∃ c, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
      (J W V : Finset (Fin d)) (H : Space d) (L P U : ℕ) (R : ℕ → ℕ)
      (p q z r k N : ℕ),
      d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
      W ⊆ J → V ⊆ J → A.Cut F W V (R p) (R q) U →
      T.Realizes F.graph A.first A.middle A.last H P → 2 ≤ r → 1 ≤ k → Monotone R →
      Each F.graph J A.left (selectionCost a r k (L+R p+U)) (Scales.budget a r k L R) R p q N →
      Each (back F.graph) J A.right (selectionCost a r k (L+R p+U))
        (Scales.budget a r k L R) R p q N →
      (d+d)*N ≤ k → p + Scan.width d (k+z) ≤ q →
      ∃ i j, WindowLeft d p q z i j ∧
        HasScan F H J W V T P (selectionCost c r k (L+R i)) (R j)
          (selectionCost c r k (L+R p+U)) := by
  obtain ⟨v,hv⟩ := Scales.scan
  obtain ⟨c,hc⟩ := selectionCost.pack a v
  refine ⟨c,?_⟩
  intro d l F A T J W V H L P U R p q z r k N hd hp hl hf hg hj hw hw' hs ht hr hk hR hu hu' hn hq
  have h' := (Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hn z)) p).trans hq
  obtain ⟨i,j,hij,h⟩ := hv F A T J W V H L P U _ _ R p q N z hd hp hl hf hg hj hw hw' hs ht
    (Scales.budget_mono _ _ _ _ hR) hR hu hu' h'
  have hL : L ≤ L+R p+U := by omega
  refine ⟨i,j,hij,h _ _ (hc r k (L+R i) hr hk).1 ?_⟩
  exact (Nat.add_le_add hL (Nat.mul_le_mul (hd.trans hL)
    (Nat.add_le_add (Nat.le_add_left ..) le_rfl))).trans (hc r k (L+R p+U) hr hk).2

end VASS.Ordinary.Raw.Terminal.Outer
