import Proofs.Upper.ActualLedger.Window
import Proofs.Upper.ActualLedger.Pool

/-! Reduce the two-sided scan to paid selection on the residual ledger. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

theorem paid_scan (hpay : HardPayment d r) : PaidScan d r := by
  obtain ⟨b,hb⟩ := fresh_signs
  obtain ⟨a,g,ha⟩ := paid_each hpay b
  obtain ⟨c,hc⟩ := sweep_window a
  obtain ⟨u,hu⟩ := window_budget d g
  refine ⟨b,c,u,?_⟩
  intro l F A T J W V H L P U R p q z n hd hp hd' hp' hl hf hg hj hw hw' hv hs hT hr hH hR k hq B hh
  rcases hb F H J W V L (R p) (R q) U A hd' hf hj hw' hv hs hh with he | he | ⟨hu',hv'⟩
  · exact .inl (.inl he)
  · exact .inl (.inr he)
  right
  obtain ⟨h₁,h₂⟩ := hf.sides hs
  obtain ⟨h₃,h₄⟩ := letters hg
  obtain ⟨hn,hk,hN⟩ := hu n P hd hp
  have h₀ : CoversClosed F.graph H := fun _ _ h => hf.space (closed_space h)
  refine hc F A T J W V H L P U R p q z r k (per_chunk d g n P) hd' hp' hl hf.used hf.space
    hj hw' hv hs hT hr (Nat.succ_pos _) hR ?_ ?_ hN hq
  · exact ha F.graph H J W _ _ _ A.left L P n U R p q k hd hp hd' hp' hf.used.length
      hf.used.updates hf.space hH hj hw hs.left h₁ hu' h₃ hr hR hn hk
  · exact ha (back F.graph) H J V _ _ _ A.right L P n U R p q k hd hp hd' hp'
      (by rw [back_length]; exact hf.used.length) (reverse_update hf.used.updates)
      h₀.reverse.space hH hj hw hs.right h₂ hv' h₄ hr hR hn hk

end VASS.Ordinary.Raw.Terminal.Outer
