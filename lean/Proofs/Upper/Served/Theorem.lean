import Proofs.Upper.Served.Reserve
import Proofs.Upper.GroupedPorts.Theorem
import Proofs.Upper.PortJoin.Theorem

/-! Choose the relative-price coefficient bound once. All the
other thresholds may be fixed later, including after the graph
and degree costs of comparisons have been estimated. -/

namespace VASS.Ordinary.Raw

open Chain Bounds

theorem served_rule : ServedRule := by
  constructor
  · rintro ⟨c,hc⟩
    exact third_rank.mp ((grouping_rule 3).mp
      ⟨c,fun J L hl hd hj => hc J L hl hd (ready_served hj)⟩)
  · intro h
    obtain ⟨c,hc⟩ := h.test.general
    exact ⟨c,fun J L hl hd hj hk _ =>
      hc J L hl hd hj.length hj.updates hj.run hk.le⟩

theorem served_cases : ServedCases := by
  obtain ⟨a,c,hc⟩ := interior_rule
  refine ⟨a,?_⟩
  intro e t f
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨r,hr⟩ := (h.elementary t).pair ((h.add (h.elementary e)).elementary c)
  obtain ⟨s,hs⟩ := outside_residual r
  obtain ⟨m,hm⟩ := ordinary_case f
  obtain ⟨g,hg⟩ := ((h.elementary r).add (h.elementary s)).add (h.elementary m)
  refine ⟨g,?_⟩
  intro d J L hl hd hj hk
  have he : elementary r L + elementary s L + elementary m L ≤ elementary g L := hg L
  have h₁ : elementary t L ≤ elementary r L := (hr L).1
  have h₂ : elementary c (L+elementary e L) ≤ elementary r L := (hr L).2
  rcases hs J L hl hd hj hk.le with hA|hR
  · exact .inl (hA.enlarge (by omega))
  rcases hc J L (elementary e L) hl hd hj with hA|hsh|⟨p,hp,hp',ht|ht⟩
  · have h₀ : L+elementary e L+c ≤ elementary c (L+elementary e L) := elementary_ge ..
    exact .inl ((constant_ports hA (by omega)).enlarge (by omega))
  · exact False.elim (hR.2.1 (hsh.mono h₂))
  · exact False.elim ((hR.2.2 p hp).not_ge (ht.trans h₂))
  have h₀ := cycleRank_le J.graph
  rcases pair_or_one (J := J) (H := elementary f L) (by omega) with hu|⟨i,hi⟩
  · exact .inr ⟨hR.mono h₁,⟨_,hp,hp',ht⟩,hu⟩
  · exact .inl ((hm J L i hl hd hj hk.le hi).enlarge (by omega))

end VASS.Ordinary.Raw
