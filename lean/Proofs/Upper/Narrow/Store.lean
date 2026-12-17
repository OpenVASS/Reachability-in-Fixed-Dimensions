import Proofs.Upper.Narrow.Extend

namespace VASS.Ordinary.Raw.Reward.Narrow

open Chain Travel Journey
variable {d L M N B D E F K T X R H p q r b : ℕ} {J : Journey d}
    {G H' W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

open Exchange Store

theorem route : ∃ c, ∀ {d : ℕ} (J : Journey d) (i : Fin d) (L B : ℕ),
    d ≤ L → Served L J → BothSigns J.graph i → Limited J.graph J.start J.word i B →
    let M := elementary c L
    ∃ U, PreparedRoute J U L ((B+1)*M) M ∧ ∃ Z, U.graph ⊆ Exchange.box J.graph i Z := by
  obtain ⟨c,hc⟩ := Exchange.size
  refine ⟨c,?_⟩
  intro d J i L B hd hj hi hb M
  obtain ⟨hl,hv,hs,hw,hf⟩ := hj
  let K := B+radius L*L
  have hk : B ≤ K := Nat.le_add_right ..
  have hx := (hb [] _ _ rfl (.nil _)).trans hk
  have hy := (hb _ [] _ (List.append_nil _).symm hw).trans hk
  have ht : InBox J.graph (Eliminate.unit i) K J.start J.word := by
    intro u v z h hu
    simpa using (hb u v z h hu).trans hk
  obtain ⟨u,hu,hp⟩ := Store.forward hw ht
  have hr := Exchange.actual hs hx hu
  obtain ⟨js,bs,hr'⟩ := component_split _ _ _ _ hr
  refine ⟨stored J i K u,⟨Exchange.reduce hv (live hi) hx hy hr
    (Exchange.length hl (hc L).2),js,bs,hr',?_,?_⟩,K,Exchange.trim_sub⟩
  · exact (bridge_count hs hf hd hl hv hi hx le_rfl hr (limited hx hb hp) hr').trans (hc L).1
  · exact fun _ hj hm => paid (live hi) hr hr' hj hm

end VASS.Ordinary.Raw.Reward.Narrow
