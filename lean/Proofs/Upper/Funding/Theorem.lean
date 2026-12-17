import Proofs.Upper.Funding.Ordinary

namespace VASS.Ordinary.Raw

open Chain Bounds

variable {d H : ℕ} {J : Journey d}

theorem pair_or_one (hd : 0 < d) :
    (∃ i j, i ≠ j ∧ Unfunded J H i ∧ Unfunded J H j) ∨
    ∃ i, ∀ j, Unfunded J H j → j = i := by
  by_cases h : ∃ i, Unfunded J H i
  · obtain ⟨i,hi⟩ := h
    by_cases e : ∀ j, Unfunded J H j → j = i
    · exact .inr ⟨i,e⟩
    push Not at e
    obtain ⟨j,hj,he⟩ := e
    exact .inl ⟨j,i,he,hj,hi⟩
  exact .inr ⟨⟨0,hd⟩,fun j hj => False.elim (h ⟨j,hj⟩)⟩

theorem twin_implication : TwinImplication := by
  obtain ⟨a,ha⟩ := boundary_implication
  refine ⟨a,?_⟩
  intro e t f
  rw [← ha e t]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨c,hc⟩ := ordinary_case f
    have h := elementary_start (id : ℕ → ℕ)
    obtain ⟨g,hg⟩ := (h.elementary b).pair (h.elementary c)
    refine ⟨g,?_⟩
    intro d J L hl hd hj hk hs hn
    have h₀ := cycleRank_le J.graph
    rcases pair_or_one (J := J) (H := elementary f L) (by omega) with hp|⟨i,hi⟩
    · exact (hb J L hl hd hj hk hs hn hp).enlarge (hg L).1
    · exact (hc J L i hl hd (ready_served hj) hk.le hi).enlarge (hg L).2
  · rintro ⟨b,hb⟩
    exact ⟨b,fun J L hl hd hj hk hs hn _ => hb J L hl hd hj hk hs hn⟩

end VASS.Ordinary.Raw
