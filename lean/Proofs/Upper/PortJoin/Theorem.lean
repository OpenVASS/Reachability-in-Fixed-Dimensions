import Proofs.Upper.PortJoin.Join
import Proofs.Upper.SplitVisit.Theorem

/-! Split on the support of the old word. Each intervening edge
has a fixed scheme. No endpoint on this route is size-bounded. -/

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}


open Chain Linear

variable {D E M N P R' : ℕ}

namespace Chain

open Bounds
variable {js : List (Journey d)} {bs : List (Arc d)} {k : ℕ}

theorem HasPorts.route (h : Itinerary js bs x w y)
    (hd : d ≤ L) (hv : BoundUpdates G L) (hb : bs ⊆ G)
    (hj : ∀ J ∈ js, HasPorts ⟨G,J.word,J.start,J.finish⟩ D) :
    HasPorts ⟨G,w,x,y⟩ (D+bs.length*(D+L+8)) := by
  induction h with
  | last J => exact (hj J List.mem_cons_self).enlarge (Nat.le_add_right ..)
  | @step J js bs a x w y hf h ih =>
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hb
    have he := HasPorts.fixed (.single ha hf) hv hd (Nat.le_add_right L 6)
      (by simp) (by omega)
    have ht := ih hb (fun _ hm => hj _ (List.mem_cons_of_mem _ hm))
    refine ((hj J List.mem_cons_self).join (he.join ht)).enlarge ?_
    rw [List.length_cons,add_mul,one_mul]
    omega

theorem PortTest.general (h : PortTest k) : GeneralTest k := by
  obtain ⟨c,hc⟩ := h
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := (h.elementary c).add (h.mul (((h.elementary c).add h).add (.const 8)))
  refine ⟨b,?_⟩
  rintro d ⟨G,w,x,y⟩ L hL hd hl hv hw hk
  change Run G x w y at hw
  have hsub : w.dedup ⊆ w := fun _ he => List.mem_dedup.mp he
  have hs : w.dedup ⊆ G := List.Subset.trans hsub hw.subset
  have hL' := (clamp_length (List.nodup_dedup w) hs).trans hl
  have hv' : BoundUpdates w.dedup L := fun a ha => hv a (hs ha)
  have hw' := hw.restrict (H := w.dedup) (by intro a ha;exact List.mem_dedup.mpr ha)
  obtain ⟨js,bs,hr⟩ := component_split _ _ _ _ hw'
  have hj : ∀ J ∈ js, HasPorts ⟨G,J.word,J.start,J.finish⟩ (elementary c L) := by
    intro J hj
    have hg := hr.slots J hj
    have he := List.Subset.trans hg.sub hs
    have hp := (singleton hg (hr.local_words hsub J hj) hL' hv').1
    exact (hc J L hL hd hp ((cycleRank_mono he).trans hk)).mono he
  have hu := (clamp_length hr.distinct hr.bridges).trans hL'
  exact (HasPorts.route hr.itinerary hd hv (List.Subset.trans hr.bridges hs) hj).enlarge
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _).trans (hb L))

theorem support_removal : SupportRemoval := by
  intro k
  refine ⟨PortTest.general,?_⟩
  rintro ⟨c,hc⟩
  refine ⟨c,?_⟩
  rintro d J L hL hd ⟨hl,hv,_,hw,_⟩ hk
  exact hc J L hL hd hl hv hw hk

end Chain
end VASS.Ordinary.Raw
