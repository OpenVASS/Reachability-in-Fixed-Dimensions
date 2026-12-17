import Proofs.Upper.Lineup.Prices

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered

noncomputable section

variable {d h l r c M N P R W S Q T D : ℕ}

namespace Lineup

variable {L : Lineup d h}

theorem alternative : Alternative := by
  obtain ⟨c,hc⟩ := prepare
  refine ⟨c,?_⟩
  intro d h L M P R N W S Q T n z E hn sc hw hp hl hz
  obtain ⟨B,ha⟩ := hc L M P R N W S Q T hn sc hw hp hl
  rcases Assembly.choice (L.assemble B) (Panel.room M) R P W S Q T n z E
    ha.size ha.local_data (ha.design hz) hp sc with ⟨i,b,j,hj,hb⟩|⟨u,m,hs⟩|⟨i,hr⟩
  · exact .inr (.inl (ha.low_mark i b j hj hb))
  · exact .inl (ha.closed hs)
  · exact .inr (.inr (ha.prices hz i hr))

end Lineup
end
end VASS.Ordinary.Raw.Terminal
