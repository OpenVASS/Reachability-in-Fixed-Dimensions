import Statements.OuterSweep
import Proofs.Upper.OuterLetters.Alphabet
import Proofs.Upper.OuterLetters.Frame
import Proofs.Upper.OuterLetters.Geometry

/-! Both directions use the same entry alphabet and selection constants. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}

open Scales

theorem framed_scan_at : FramedScanAt := by
  obtain ⟨b,hb⟩ := fresh_signs
  refine ⟨b,?_⟩
  intro a₀
  obtain ⟨a,hm,ha⟩ := late_or_each a₀
  obtain ⟨v,hv⟩ := Scales.scan
  obtain ⟨c,hc⟩ := selectionCost.pack a v
  refine ⟨a,c,hm,?_⟩
  intro d l F A T J W V H L P U R p q z r k hd hp hl hf hg hj hw hw' hv' hs hT hr hk hH hR hn B hh
  rcases hb F H J W V L (R p) (R q) U A hd hf hj hw' hv' hs hh with he | he | ⟨hu,hu'⟩
  · exact .inl (.inl he)
  · exact .inl (.inr he)
  obtain ⟨h₁,h₂⟩ := hf.sides hs
  obtain ⟨h₃,h₄⟩ := letters hg
  have h₀ : CoversClosed F.graph H := fun _ _ h => hf.space (closed_space h)
  right
  rcases ha F.graph H J W _ _ _ A.left L P B U R p q r k hd hf.used.length hf.used.updates
      hf.space hH hw hs.left h₁ hu h₃ hr hk hR with he | ht
  · exact .inl he
  right
  rcases ha (back F.graph) H J V _ _ _ A.right L P B U R p q r k hd
      (by rw [back_length]; exact hf.used.length) (reverse_update hf.used.updates)
      h₀.reverse.space hH hw hs.right h₂ hu' h₄ hr hk hR with he | ht'
  · exact .inl he
  right
  let E := selectionCost a r k (L+R p+U)
  let C := Scales.budget a r k L R
  obtain ⟨i,j,hij,h⟩ := hv F A T J W V H L P U E C R p q _ z hd hp hl hf.used hf.space hj
    hw' hv' hs hT (Scales.budget_mono _ _ _ _ hR) hR ht ht' hn
  have hL : L ≤ L+R p+U := by omega
  refine ⟨i,j,hij,h _ _ (hc r k (L+R i) hr hk).1 ?_⟩
  exact (Nat.add_le_add hL (Nat.mul_le_mul (hd.trans hL)
    (Nat.add_le_add (Nat.le_add_left ..) le_rfl))).trans (hc r k (L+R p+U) hr hk).2

theorem framed_scan : FramedScan := by
  obtain ⟨b,hb⟩ := framed_scan_at
  obtain ⟨a,c,_,h⟩ := hb 0
  exact ⟨b,a,c,h⟩

end VASS.Ordinary.Raw.Terminal.Outer
