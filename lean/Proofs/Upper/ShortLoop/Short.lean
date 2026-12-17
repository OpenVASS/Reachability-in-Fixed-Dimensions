import Proofs.Upper.ShortLoop.Join
import Proofs.Upper.Mixed.Points

/-! Restrict to the support of the long closed word. All cycle
roots there communicate, so the slope alternative is the only
possible obstruction to a short loop. -/

namespace VASS.Ordinary.Raw.Reward

open Journey
variable {d L M N B D E F t n p q r : ℕ} {J : Journey d}
    {G H w u v c : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {a b x y σ : ℤ}

theorem base_mem (hw : Walk H q u q) (hn : u ≠ []) (hh : H ⊆ w) :
    q ∈ w.map Arc.src ++ [p] := by
  cases hw with
  | nil => contradiction
  | cons ha _ =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hh ha,rfl⟩)

theorem short_loop : ShortLoop := by
  obtain ⟨c,hc⟩ := joined_pair
  refine ⟨c,?_⟩
  rintro d G L i k σ hl hv hσ ⟨p,w,hw,hi,hg⟩
  let H := w.dedup
  have hs : H ⊆ w := fun _ he => List.mem_dedup.mp he
  have hh : H ⊆ G := hs.trans hw.subset
  have hw' := Exchange.restrict_walk (H := H) hw (by intro a ha;exact List.mem_dedup.mpr ha)
  have hl' := (clamp_length (List.nodup_dedup w) hh).trans hl
  have hv' : BoundUpdates H L := fun _ h => hv _ (hh h)
  rcases alternatives _ _ i k σ hl' hv' hσ with ⟨u,hu,hi',hg'⟩|⟨u,v,h⟩|h
  · obtain ⟨q,hq⟩ := hu.1
    exact ⟨q,u,⟨hq.mono hh,hi',hg'⟩,hu.length_le.trans
      (hl'.trans ((Nat.le_add_right ..).trans (elementary_ge ..)))⟩
  · obtain ⟨q,hq⟩ := h.1.1
    obtain ⟨r,hr⟩ := h.2.1.1
    have he := hw'.component (base_mem hq h.1.2.1 hs) (base_mem hr h.2.1.2.1 hs)
    obtain ⟨u,⟨hu,hx,hy⟩,hl⟩ := hc H L i k σ _ _ _ _ hl' hv' hσ h hq hr he
    exact ⟨_,_,⟨hu.mono hh,hx,hy⟩,hl⟩
  · exact (no_loop h ⟨_,_,hw',hi,hg⟩).elim

end VASS.Ordinary.Raw.Reward
