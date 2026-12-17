import Proofs.Upper.Reversible.Cases

/-! A free choice of elementary cutoff on all the excluded cases.
In particular low prices and shallow visits can be disposed of
after fixing the access and margin parameters. -/

namespace VASS.Ordinary.Raw

open Chain Bounds

theorem outside_residual (t : ℕ) :
    ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
      0 < L → d ≤ L → Served L J → cycleRank J.graph ≤ 3 →
      HasPorts J (elementary c L) ∨ Residual J (elementary t L) := by
  obtain ⟨a,ha⟩ := unpriced_three
  obtain ⟨b,hb⟩ := cheap_cost t
  obtain ⟨r,hr⟩ := shallow_cost t
  have he := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := ((he.elementary a).add (he.elementary b)).add (he.elementary r)
  refine ⟨c,?_⟩
  intro d J L hl hd h hk
  have he : elementary a L + elementary b L + elementary r L ≤ elementary c L := hc L
  by_cases h₁ : NoPrice J.graph
  · exact .inl ((ha J L hl hd h hk h₁).enlarge (by omega))
  by_cases h₂ : ShallowAt J (elementary t L)
  · exact .inl ((hr J L hd h hk h₂).enlarge (by omega))
  by_cases h₃ : ∀ p : Price d, p.Proper J.graph → elementary t L < p.total J.start J.finish
  · exact .inr ⟨of_not_not (NoPrice.iff.not.mp h₁),h₂,h₃⟩
  push Not at h₃
  obtain ⟨p,hp,he'⟩ := h₃
  exact .inl ((hb J L hd h hk p hp he').enlarge (by omega))

theorem residual_implication : ResidualImplication := by
  intro t
  rw [← third_rank]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := outside_residual t
    have he := elementary_start (id : ℕ → ℕ)
    obtain ⟨c,hc⟩ := (he.elementary a).pair (he.elementary b)
    refine ⟨c,?_⟩
    intro d J L hl hd h hk
    rcases hb J L hl hd (ready_served h) hk.le with hs|hs
    · exact hs.enlarge (hc L).2
    · exact (ha J L hl hd h hk hs).enlarge (hc L).1
  · rintro ⟨a,ha⟩
    exact ⟨a,fun J L hl hd h hk _ => ha J L hl hd h hk⟩

end VASS.Ordinary.Raw
