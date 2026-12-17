import Proofs.Upper.ScannedInput.Lines
import Proofs.Upper.SelectedSide.Mixed

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

theorem staged_input : StagedInput := by
  obtain ⟨a,ha⟩ := staged_rule
  refine ⟨a,?_⟩
  intro d l F A T J W V H L P X h U M B N hd hp hl hf hg hj hw hv hc ht hm hn
  apply ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hg hj hw hv hc ht hm hn
  · exact elementary_mono a (by omega)
  · have := elementary_ge a (L+X+M+B)
    omega
  · exact le_rfl

theorem mixed_scan : MixedScan := by
  obtain ⟨a,ha⟩ := staged_rule
  obtain ⟨b,c,hb⟩ := mixed_side
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨a',ha'⟩ := (e.add (e.elementary b)).elementary a
  obtain ⟨b',hb'⟩ := e.add (e.elementary c)
  refine ⟨a',b',?_⟩
  intro d l F A T J W V H L P X h U hd hp hl hf hg hj hw hv hc ht h₁ h₂
  have hk : CoversClosed F.graph H := fun _ _ h => hg (closed_space h)
  have hm := hb _ _ _ _ _ _ _ _ _ _ _ _ hd hf.length hf.updates hk hc.left h₁
  have hn := hb _ _ _ _ _ _ _ _ _ _ _ _ hd
    (by rw [back_length];exact hf.length) (reverse_update hf.updates) hk.reverse hc.right h₂
  have hM : elementary a (L+X+elementary b (L+X)) ≤ elementary a' (L+X) := ha' _
  apply ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hg hj hw hv hc ht hm hn hM
  · have := elementary_ge a (L+X+elementary b (L+X))
    omega
  · exact (Nat.add_le_add (by omega : L ≤ L+X+U) le_rfl).trans (hb' (L+X+U))

theorem mixed_of_four {d : ℕ} {H : Space d} (h : dimension H ≤ 4)
    (J : Finset (Fin d)) (cs : List (Chunk d)) : MixedParts H J cs := by
  intro A _
  have := projection_ranks.1 H A.waiting
  by_cases he : rankOn H A.waiting ≤ 2
  · exact .inr he
  exact .inl (.inl (by omega))

theorem rank_four_scan : RankFourScan := by
  obtain ⟨a,b,hb⟩ := mixed_scan
  refine ⟨a,b,?_⟩
  intro d l F A T J W V H L P X h U hd hp hl hf hg hj hw hv hc ht hr
  exact hb _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hg hj hw hv hc ht
    (mixed_of_four hr _ _) (mixed_of_four hr _ _)

end VASS.Ordinary.Raw.Terminal
