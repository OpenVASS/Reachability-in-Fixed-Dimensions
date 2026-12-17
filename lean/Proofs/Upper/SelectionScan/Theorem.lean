import Proofs.Upper.SelectionScan.Part

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d c k l p q r L M V₀ h s U B E D S N X K z a b : ℕ} {G w u v : List (Arc d)}
    {x y : Config d} {J W V : Finset (Fin d)} {A : Chunk d} {H : Space d}
    {t : List (Site d)} {Z : MovementPlan d} {m : List (MovementPlan d)}
    {cs : List (Chunk d)} {R C : ℕ → ℕ}

open Scales

theorem selectionCost.pack (a b : ℕ) :
    ∃ c, ∀ r k X, 2 ≤ r → 1 ≤ k →
      let Y := selectionCost a r k X
      elementary b (X+Y) ≤ selectionCost c r k X ∧
      X+X*(X+Y) ≤ selectionCost c r k X := by
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨z,hz⟩ := ((e.add e).elementary b).add (e.add (e.mul (e.add e)))
  refine ⟨a+z+2,?_⟩
  intro r k X hr hk Y
  have hx : X ≤ Y := (Nat.le_add_right ..).trans (selectionCost.ge ..)
  have h : elementary b (Y+Y) + (Y+Y*(Y+Y)) ≤ elementary z Y := hz _
  have he := h.trans (selectionCost.compose hr hk le_rfl)
  exact ⟨(elementary_mono b (Nat.add_le_add_right hx Y)).trans ((Nat.le_add_right ..).trans he),
    (Nat.add_le_add hx (Nat.mul_le_mul hx (Nat.add_le_add_right hx _))).trans
      ((Nat.le_add_left ..).trans he)⟩

theorem selection_scan : SelectionScan := by
  obtain ⟨a,ht⟩ := pick
  obtain ⟨b,hb⟩ := scan
  obtain ⟨c,hc⟩ := selectionCost.pack a b
  refine ⟨c,?_⟩
  intro d l F A T J W V H L P U R p q z r k hd hp hl hf hg hj hw hv hs hT hr hk h₁ h₂ hR hn
  let E := selectionCost a r k (L+R p+U)
  let C := Scales.budget a r k L R
  have h₀ : CoversClosed F.graph H := fun _ _ h => hg (closed_space h)
  have h₃ : Each F.graph J A.left E C R p q (StockPath.contactCost d) :=
    fun _ ha => ht _ _ _ _ _ _ _ _ _ r k hd hf.length hf.updates h₀
      (hs.left.parts _ ha).1 hr hk (h₁ _ ha) hR
  have h₄ : Each (back F.graph) J A.right E C R p q (StockPath.contactCost d) :=
    fun _ ha => ht _ _ _ _ _ _ _ _ _ r k hd (by rw [back_length];exact hf.length)
      (reverse_update hf.updates) h₀.reverse (hs.right.parts _ ha).1 hr hk (by rw [back_length];exact h₂ _ ha) hR
  obtain ⟨i,j,hij,h⟩ := hb F A T J W V H L P U E C R p q _ z hd hp hl hf hg hj hw hv hs hT
    (budget_mono _ _ _ _ hR) hR h₃ h₄ hn
  have hL : L ≤ L+R p+U := by omega
  refine ⟨i,j,hij,h _ _ (hc r k (L+R i) hr hk).1 ?_⟩
  exact (Nat.add_le_add hL (Nat.mul_le_mul (hd.trans hL)
    (Nat.add_le_add (Nat.le_add_left ..) le_rfl))).trans (hc r k (L+R p+U) hr hk).2

theorem rank_scan : RankScan := by
  obtain ⟨c,h⟩ := selection_scan
  refine ⟨c,?_⟩
  intro d l F A T J W V H L P U R p q z r k hd hp hl hf hg hj hw hv hs hT hr hk hH
  exact h F A T J W V H L P U R p q z r k hd hp hl hf hg hj hw hv hs hT hr hk
    (fun _ _ => hH.selectable J _) (fun _ _ => hH.selectable J _)

end VASS.Ordinary.Raw.Terminal
