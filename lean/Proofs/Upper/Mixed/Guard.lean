import Proofs.Upper.Mixed.Filter

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem upgrade (hs : J.instanceOf.stronglyConnected) (hx : J.start.stock i ≤ B)
    (hu : Walk (box J.graph i B) (up i B J.start).pc u p)
    (hw : Walk (box J.graph i B) p w q)
    (he : ∀ s t, w = s ++ t → ∀ j, Plane.Parallel J.graph i j →
      0 ≤ (J.start.stock j : ℤ) + effect u j + effect s j) :
    w ⊆ trim J.graph J.start i B := by
  intro a ha
  obtain ⟨s,t,rfl,hh,_⟩ := hw.at_source ha
  have h := hw.subset ha
  refine mem_trim.mpr ⟨h,permitted hs hx (hu.append (hh.append (.single h))) ?_⟩
  intro j hj
  rw [effect_append,← add_assoc]
  exact he (s ++ [a]) t (by simp) j hj

theorem actual (hs : J.instanceOf.stronglyConnected) (hx : J.start.stock i ≤ B)
    (hw : Run (box J.graph i B) (up i B J.start) w y) :
    Run (trim J.graph J.start i B) (up i B J.start) w y := by
  apply hw.restrict
  apply upgrade hs hx (.nil _) hw.walk
  rintro s t rfl j _
  obtain ⟨z,hz,_⟩ := hw.cut
  rw [effect_nil,add_zero]
  exact (hz.effect_eq j).symm ▸ Int.natCast_nonneg (z.stock j)

theorem floor (hj : Plane.Parallel G i j) :
    Floor (trim G x i B) (up i B x) j := by
  intro q w h
  induction w using List.reverseRecOn generalizing q with
  | nil => simp
  | append_singleton w a _ =>
    obtain ⟨_,_,ha⟩ := h.cut
    obtain ⟨_,he,hg⟩ := Walk.cons_iff.mp ha
    have heq : a.dst = q := List.mem_singleton.mp hg.start
    rw [← heq] at h
    exact (mem_trim.mp he).2 _ (h.mono trim_sub) j hj

theorem reverse_floor (hw : Run G x w y) (hr : ReachControl G y.pc x.pc)
    (hf : Floor G x j) (hi : Silent G j)
    (hs : (Instance.mk x y G).stronglyConnected) : Floor (back G) y j := by
  intro q v hv
  have hu := hv.reverse
  rw [back_back] at hu
  have ht : (Instance.mk x y G).control q := by
    rcases hu.start with h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact .inr (.inr ⟨a,hu.subset ha,.inl rfl⟩)
    · exact .inr (.inl (List.mem_singleton.mp h))
  obtain ⟨a,ha⟩ := Instance.traffic hs (.inl rfl) ht
  obtain ⟨c,hc⟩ := hr
  have hm := ((ha.append hu).append hc).inactive hi
  have hn := (hw.walk.append hc).inactive hi
  have he := hw.effect_eq j
  have hl := hf q a ha
  rw [effect_append,effect_append,effect_back] at hm
  rw [effect_append] at hn
  omega

end VASS.Ordinary.Raw.Exchange
