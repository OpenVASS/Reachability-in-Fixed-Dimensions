import Proofs.Upper.ShortLoop.Short

namespace VASS.Ordinary.Raw.Reward

open Journey
variable {d L M N B D E F t n p q r : ℕ} {J : Journey d}
    {G H w u v c : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {a b x y σ : ℤ}

open Bounds

theorem loop_alternative : LoopAlternative := by
  obtain ⟨a,ha⟩ := forced_reward
  obtain ⟨b,hb⟩ := short_loop
  obtain ⟨_,hs⟩ := joined_pair
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := (h.elementary a).pair (h.elementary b)
  refine ⟨c,?_⟩
  intro d J π i k σ L F hl hv hw hp hσ hg hf hn ht hi H
  have hl' : H.length ≤ L := (Price.free_length _ _).trans hl
  have hv' : BoundUpdates H L := fun _ e => hv _ (Price.free_subset _ _ e)
  by_cases hr : Repeatable H i k σ
  · obtain ⟨q,w,hh,he⟩ := hb _ _ _ _ _ hl' hv' hσ hr
    exact .inl ⟨q,w,hh,he.trans (hc L).2⟩
  refine .inr ⟨hr,?_⟩
  rcases ha _ _ _ _ _ _ _ hl hv hw hp hσ hg ((hc L).1.trans hf) hn ht hi with
    ⟨w,⟨⟨q,hq⟩,_⟩,hx,hy⟩ | ⟨u,v,he⟩
  · exact (hr ⟨q,w,hq,hx,hy⟩).elim
  obtain ⟨p,hp'⟩ := he.1.1
  obtain ⟨q,hq'⟩ := he.2.1.1
  refine ⟨p,q,u,v,he,hp',hq',fun h => ?_⟩
  obtain ⟨w,hh,_⟩ := hs H L _ _ _ _ _ _ _ hl' hv' hσ he hp' hq' h
  exact hr ⟨_,_,hh⟩

end VASS.Ordinary.Raw.Reward
