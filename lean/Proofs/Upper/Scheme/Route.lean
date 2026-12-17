import Proofs.Upper.Scheme.Project

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}

variable {js : List (Journey d)} {bs : List (Arc d)}

def LocalFlat (k L B : ℕ) :=
  ∀ {d : ℕ} (J : Journey d), d ≤ L → Chain.Ready L (.visit J) →
    cycleRank J.graph ≤ k → Flat J.graph J.start J.finish B

theorem route_flat (hw : Itinerary js bs x w y) (he : bs ⊆ G)
    (hf : ∀ J ∈ js, Flat G J.start J.finish B) :
    Flat G x y ((bs.length+1)*(B+2)) := by
  induction hw with
  | last J =>
    exact (hf J List.mem_cons_self).weaken (by simp)
  | @step J js bs a z w y ha _ ih =>
    obtain ⟨hg,hs⟩ := List.cons_subset.mp he
    have ht := ih hs (fun _ h => hf _ (List.mem_cons_of_mem _ h))
    apply ((hf J List.mem_cons_self).append ((Flat.edge hg ha).append ht)).weaken
    rw [List.length_cons,Nat.succ_mul (bs.length+1)];omega

theorem LocalFlat.route (h : LocalFlat k L B) (hd : d ≤ L)
    (hl : G.length ≤ L) (hv : BoundUpdates G L) (hk : cycleRank G ≤ k) (hw : Run G x w y) :
    Flat G x y ((L+1)*(B+2)) := by
  have ht : w.dedup ⊆ w := fun _ e => List.mem_dedup.mp e
  have hs := ht.trans hw.subset
  have hn := (clamp_length (List.nodup_dedup w) hs).trans hl
  have hg := hw.restrict (H := w.dedup) (fun _ e => List.mem_dedup.mpr e)
  obtain ⟨js,bs,hr⟩ := component_split _ _ _ _ hg
  have hm := (clamp_length hr.distinct hr.bridges).trans hn
  apply Flat.weaken _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm))
  apply route_flat hr.itinerary (hr.bridges.trans hs)
  intro J hj
  have e := hr.slots J hj
  have hsub := e.sub.trans hs
  exact (h J hd ⟨e.length_le.trans hn,fun _ g => hv _ (hsub g),e.strong,e.run,
    hr.local_words ht J hj⟩ ((cycleRank_mono hsub).trans hk)).mono hsub

theorem schemes (h : ∃ c, ∀ L, LocalFlat k L (elementary c L)) : SchemeBase k := by
  obtain ⟨c,hc⟩ := h
  have hL := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := (hL.add (.const 1)).mul ((hL.elementary c).add (.const 2))
  exact ⟨b,fun _ _ _ _ L hd hl hv hk hw => ((LocalFlat.route (@hc L)) hd hl hv hk hw).weaken (hb L)⟩

theorem scheme_one : SchemeBase 1 := by
  obtain ⟨c,hc⟩ := Line.single_power
  have hL := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := (hL.elementary c).add (.const 1)
  refine schemes ⟨b,?_⟩
  rintro L d J hd ⟨hl,hv,hs,hw,he⟩ hk
  obtain ⟨u,c,v,n,h₁,h₂⟩ := hc J L hd hl hv hs hw he hk
  exact (Flat.of_power h₁ h₂).weaken (hb L)

end VASS.Ordinary.Raw
