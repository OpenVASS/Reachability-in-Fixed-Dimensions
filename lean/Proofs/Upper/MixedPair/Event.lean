import Proofs.Upper.MixedPair.Prepare
import Proofs.Upper.MixedPair.Tree
import Proofs.Upper.MixedTree.Edit

/-! Convert the children to the current threshold and count their still active marks. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping Bounds

variable {d r b L K N P M U l n : ℕ} {F : Journey d} {H : Space d} {s : Chain d}
  {e : Entry} {j : Job d} {R : Journey d → Prop}

variable {X Y : ℕ}

theorem retag (u : Tree d (Job d)) (t : Tier)
    (h : Pending.children P t (u.items.map (Job.pending X))) :
    Pending.children P t (u.items.map (Job.pending Y)) := by
  cases t <;> simp [Pending.children,Job.pending] at h ⊢ <;> exact h

theorem Event.mono (h : Event r b R e L K j) (hk : K ≤ N) :
    Event r b R e L N j := by
  rcases h with ⟨ht,⟨i,hi,he⟩|⟨i,hi,he⟩⟩ | ⟨u,hu,hp,hs,hv,hc⟩
  · exact .inl ⟨ht,.inl ⟨i,hi,he.trans hk⟩⟩
  · exact .inl ⟨ht,.inr ⟨i,hi,he.trans hk⟩⟩
  exact .inr ⟨u,hu.mono hk,hp,hs.trans hk,fun a ha => (hv a ha).mono hk,retag u _ hc⟩

theorem lower_event (ht : j.tier = .last) (h : LowerAt r j.visit N) :
    Event r b R e X N j := by
  obtain ⟨s,hs,hp,hr,hl⟩ := h
  refine .inr ⟨.low s,⟨hs,hr⟩,hp,hl,fun _ h => False.elim (List.not_mem_nil h),?_⟩
  rw [ht,Pending.children]
  rfl

theorem trim_event (ht : j.tier = .framed) (h : TrimAt r j.visit e.cap N)
    (hn : N ≤ Y) (hsize : N*(2*N+1) ≤ Y) :
    Event r b R e X Y j := by
  obtain ⟨s,hs,hp,hc,hl⟩ := h
  obtain ⟨q,t,hv,hdata⟩ := expose_native hs
  have lay := hv.finish hp hl hc
  obtain ⟨u,hu,eu,fu⟩ := relabel t lay.ready
  refine .inr ⟨u,hu.mono hn,?_,?_,?_,?_⟩
  · rw [eu]
    exact lay.represents
  · rw [eu]
    exact lay.leaves.trans hsize
  · intro a ha
    rw [fu] at ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    have hw := lay.valid z hz
    exact ⟨hw.1.enlarge hn,le_rfl,hw.2.1,(hdata z hz).enlarge hn⟩
  · rw [ht,Pending.children,fu,List.length_map,List.length_map]
    refine ⟨lay.count,?_⟩
    intro p ha
    obtain ⟨a,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    rfl

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
