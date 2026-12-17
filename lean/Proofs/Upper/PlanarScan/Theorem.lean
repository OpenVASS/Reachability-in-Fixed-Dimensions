import Proofs.Upper.PlanarScan.Pair

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d l p q r L M V₀ h s U B E D S N X K z a b : ℕ} {G w u v : List (Arc d)}
    {x y : Config d} {J W V : Finset (Fin d)} {A : Chunk d} {H : Space d}
    {t : List (Site d)} {Z : MovementPlan d} {m : List (MovementPlan d)}
    {cs : List (Chunk d)} {R C : ℕ → ℕ}

open Scales

theorem planar_scan : PlanarScan := by
  obtain ⟨a,b,ht⟩ := Scales.planar
  obtain ⟨c,hc⟩ := Scales.scan
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨a',ha'⟩ := (e.add (e.elementary a)).elementary c
  obtain ⟨b',hb'⟩ := e.add (e.mul (e.add (e.elementary b)))
  refine ⟨a',b',?_⟩
  intro d l F A T J W V H L P U R p q z hd hp hl hf hg hj hw hv hs hT h₁ h₂ hr hn
  have hk : CoversClosed F.graph H := fun _ _ h => hg (closed_space h)
  have h₃ : Each F.graph J A.left (elementary b (L+R p+U)) (cap a L R) R p q
      (StockPath.contactCost d) :=
    fun _ ha => ht _ _ _ _ _ _ _ _ _ hd hf.length hf.updates hk
      (hs.left.parts _ ha).1 (h₁ _ ha) hr
  have h₄ : Each (back F.graph) J A.right (elementary b (L+R p+U)) (cap a L R) R p q
      (StockPath.contactCost d) :=
    fun _ ha => ht _ _ _ _ _ _ _ _ _ hd (by rw [back_length];exact hf.length)
      (reverse_update hf.updates) hk.reverse (hs.right.parts _ ha).1 (h₂ _ ha) hr
  obtain ⟨i,j,hij,h⟩ := hc F A T J W V H L P U _ _ R p q _ z hd hp hl hf hg hj hw hv
    hs hT (cap_mono _ _ hr) hr h₃ h₄ hn
  refine ⟨i,j,hij,h _ _ (ha' (L+R i)) ?_⟩
  have hL : L ≤ L+R p+U := by omega
  exact (Nat.add_le_add hL (Nat.mul_le_mul (hd.trans hL)
    (Nat.add_le_add (Nat.le_add_left ..) le_rfl))).trans (hb' (L+R p+U))

theorem planar_of_five (h : dimension H ≤ 5) (J : Finset (Fin d)) (cs : List (Chunk d)) :
    PlanarParts H J cs := by
  intro A _
  have := rank_sum H A.waiting
  by_cases he : rankOn H A.waiting ≤ 2
  · exact .inl (.inr he)
  exact .inr (by omega)

theorem rank_five_scan : RankFiveScan := by
  obtain ⟨a,b,hb⟩ := planar_scan
  refine ⟨a,b,?_⟩
  intro d l F A T J W V H L P U R p q z hd hp hl hf hg hj hw hv hs ht hh
  exact hb _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hg hj hw hv hs ht
    (planar_of_five hh _ _) (planar_of_five hh _ _)

end VASS.Ordinary.Raw.Terminal
