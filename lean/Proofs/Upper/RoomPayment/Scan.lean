import Proofs.Upper.RoomPayment.Chunk
import Proofs.Upper.Eight.Theorem

/-! Use the two-side argument of ActualLedger with the enlarged allowance on the last chunk. The scan still has the original statement. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
    {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
    {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
    {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Scales

theorem room_each (hh : RoomPayment d r) (b : ℕ) :
    ∃ c g, ∀ (G : List (Arc d)) (H : Space d) (J W : Finset (Fin d))
      (x y : Config d) (w : List (Arc d)) (t : List (Chunk d))
      (L P n U : ℕ) (R : ℕ → ℕ) (p q k : ℕ),
      d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L →
      cycleSpace G ≤ H → SmallSpace H L → dimension H ≤ r+4 → Supported J H → Responsive J H →
      Sweep G (R p) (R q) U W x w y t → Fresh.Along G x w H L →
      Directions H J (elementary b (L+R p)) t → Alphabet G P →
      2 ≤ r → Monotone R → d+P+1 ≤ k → per_chunk d g n P ≤ k →
      Each G J t (selectionCost c r k (L+R p+U)) (Scales.budget c r k L R) R p q
        (per_chunk d g n P) := by
  obtain ⟨a,g,ha⟩ := room_request hh b
  obtain ⟨c,hc,ht⟩ := late_or_request a
  refine ⟨c,g,?_⟩
  intro G H J W x y w t L P n U R p q k hd hp hd' hp' hl hv hg small hH hj hw hs hu hm ht' hr hR h₀ h₁ C hC
  rcases ht G H J W x y w t L P _ U R p q r (d+P+1) hd' hl hv hg hH hw hs hu hm ht'
      hr (by omega) hR C hC with ⟨_,h,_⟩ | h
  · apply (ha G H J C n L P U R p q k hd hp hd' hp' hl hv hg small hj hw hr hR h₁ h).map le_rfl
    intro i j h
    exact h.relax (selectionCost.mono hc le_rfl le_rfl le_rfl)
      (selectionCost.mono hc le_rfl le_rfl le_rfl) le_rfl
  apply h.map (show StockPath.contactCost d ≤ per_chunk d g n P by unfold per_chunk; omega)
  intro i j h
  exact h.relax (selectionCost.mono le_rfl le_rfl h₀ le_rfl)
    (selectionCost.mono le_rfl le_rfl h₀ le_rfl) le_rfl

theorem room_scan (hpay : RoomPayment d r) : PaidScan d r := by
  obtain ⟨b,hb⟩ := fresh_signs
  obtain ⟨a,g,ha⟩ := room_each hpay b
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
      hf.used.updates hf.space hf.small hH hj hw hs.left h₁ hu' h₃ hr hR hn hk
  · exact ha (back F.graph) H J V _ _ _ A.right L P n U R p q k hd hp hd' hp'
      (by rw [back_length]; exact hf.used.length) (reverse_update hf.used.updates)
      h₀.reverse.space hf.small hH hj hw hs.right h₂ hv' h₄ hr hR hn hk


theorem eight_from_room (h : RoomPayment 8 3) : EightUpper :=
  eight_from_scan (room_scan h)

end VASS.Ordinary.Raw.Terminal.Outer
