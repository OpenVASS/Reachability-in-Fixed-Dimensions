import Proofs.Upper.GroupedPorts.Shape

/-! The cutoffs, costs and endpoint tests can all be chosen
after replacing proportional guards by their minima. -/

namespace VASS.Ordinary.Raw

open Chain Bounds

theorem separated_implication : SeparatedImplication := by
  obtain ⟨a,c,hc⟩ := interior_rule
  refine ⟨a,?_⟩
  intro e t f
  rw [← third_rank,← grouping_rule]
  constructor
  · rintro ⟨b,hb⟩
    have h := elementary_start (id : ℕ → ℕ)
    obtain ⟨r,hr⟩ := (h.elementary t).pair ((h.add (h.elementary e)).elementary c)
    obtain ⟨s,hs⟩ := outside_residual r
    obtain ⟨m,hm⟩ := ordinary_case f
    obtain ⟨g,hg⟩ := (((h.elementary r).add (h.elementary s)).add (h.elementary b)).add
      (h.elementary m)
    refine ⟨g,?_⟩
    intro d J L hl hd hj hk hsep
    have he : elementary r L + elementary s L + elementary b L + elementary m L ≤
        elementary g L := hg L
    have h₁ : elementary t L ≤ elementary r L := (hr L).1
    have h₂ : elementary c (L+elementary e L) ≤ elementary r L := (hr L).2
    rcases hs J L hl hd (ready_served hj) hk.le with hA|hR
    · exact hA.enlarge (by omega)
    rcases hc J L (elementary e L) hl hd (ready_served hj) with hA|hsh|⟨p,hp,hp',ht|ht⟩
    · have h₀ : L+elementary e L+c ≤ elementary c (L+elementary e L) := elementary_ge ..
      exact (constant_ports hA (by omega)).enlarge (by omega)
    · exact False.elim (hR.2.1 (hsh.mono h₂))
    · exact False.elim ((hR.2.2 p hp).not_ge (ht.trans h₂))
    have h₀ := cycleRank_le J.graph
    rcases pair_or_one (J := J) (H := elementary f L) (by omega) with hu|⟨i,hi⟩
    · exact (hb J L hl hd hj hk hsep (hR.mono h₁) ⟨_,hp,hp',ht⟩ hu).enlarge (by omega)
    · exact (hm J L i hl hd (ready_served hj) hk.le hi).enlarge (by omega)
  · rintro ⟨b,hb⟩
    exact ⟨b,fun J L hl hd hj hk hsep _ _ _ => hb J L hl hd hj hk hsep⟩

end VASS.Ordinary.Raw
