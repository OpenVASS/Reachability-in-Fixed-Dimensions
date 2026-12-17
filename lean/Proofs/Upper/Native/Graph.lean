import Proofs.Upper.Native.Intersect
import Proofs.Upper.Components.Split
import Proofs.Upper.Return.Relabel

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}

theorem native_chain : NativeChain := by
  intro d G L V h p
  obtain ⟨H,hs,hl,hv,hi⟩ := h p
  refine ⟨H,∅,hl,hv,fun q hq => ⟨q,0,0,?_,?_⟩⟩
  · intro w hw
    refine ⟨w,restrict_walk hw ?_,by simp [Inside,Restores],rfl⟩
    intro a ha
    obtain ⟨he,h₁,h₂⟩ := Slot.inside_mem.mp ((Slot.inside_walk hw hq hq).subset ha)
    exact hi _ he h₁ h₂
  · exact fun w hw _ => ⟨w,hw.mono hs,rfl⟩

theorem native_graphs : NativeGraphs := by
  intro d G L V hl hv
  exact native_chain _ _ _ fun _ => ⟨G,List.Subset.refl _,hl,hv,fun _ h _ _ => h⟩

theorem native_store : NativeStore := by
  intro d G L V B i h p
  let K := Store.product G (Eliminate.unit i) B
  obtain ⟨H,F,hl,hv,hs⟩ := h (Store.control B p)
  refine ⟨H,insert i F,hl,hv,?_⟩
  intro q hq
  have aux {p q} (h : ReachControl K p q) :
      ReachControl G (Store.control B p) (Store.control B q) := by
    obtain ⟨_,hw⟩ := h
    exact ⟨_,Store.project_walk (f := Eliminate.unit i) (List.Subset.refl _) hw⟩
  obtain ⟨r,x,y,hr⟩ := hs (Store.control B q) ⟨aux hq.1,aux hq.2⟩
  exact ⟨_,_,_,hr.store i⟩

theorem same_mono (hs : H ⊆ G) (h : SameComponent H p q) : SameComponent G p q := by
  obtain ⟨⟨_,hu⟩,⟨_,hv⟩⟩ := h
  exact ⟨⟨_,hu.mono hs⟩,⟨_,hv.mono hs⟩⟩

theorem native_slots : NativeSlots := by
  intro d G L V J hn hj p
  by_cases hp : SameComponent G J.start.pc p
  · obtain ⟨H,F,hl,hv,h⟩ := hn p
    refine ⟨H,F,hl,hv,?_⟩
    intro q hq
    have he := same_mono hj.sub hq
    obtain ⟨r,x,y,ht⟩ := h q he
    refine ⟨r,x,y,⟨fun _ hw => ht.project _ (hw.mono hj.sub),?_⟩⟩
    intro v hv hi
    obtain ⟨w,hw,hs⟩ := ht.lift v hv hi
    refine ⟨w,restrict_walk hw ?_,hs⟩
    intro a ha
    have hc := Slot.inside_walk hw (hp.trans he) (hp.trans he)
    obtain ⟨hg,h₁,h₂⟩ := Slot.inside_mem.mp (hc.subset ha)
    exact hj.full _ hg h₁ h₂
  · refine ⟨[],∅,Nat.zero_le _,by simp [BoundUpdates],?_⟩
    intro q hq
    refine ⟨q,0,0,?_,?_⟩
    · rintro (_|⟨a,w⟩) hw
      · exact ⟨[],.nil _,by simp [Inside,Restores],rfl⟩
      obtain ⟨hsrc,ha,_⟩ := Walk.cons_iff.mp hw
      have ht : J.instanceOf.control q := Or.inr (Or.inr ⟨a,ha,Or.inl hsrc⟩)
      have hs : J.instanceOf.control J.start.pc := Or.inl rfl
      have hm : SameComponent J.graph J.start.pc q :=
        ⟨Instance.traffic hj.strong hs ht,Instance.traffic hj.strong ht hs⟩
      exact (hp (same_mono hj.sub (hm.trans hq.symm))).elim
    · intro w hw _
      exact ⟨w,hw.mono (List.nil_subset _),rfl⟩

end VASS.Ordinary.Travel
