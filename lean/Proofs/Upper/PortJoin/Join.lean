import Proofs.Upper.PortJoin.Model

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}


open Chain Linear

variable {D E M N P R' : ℕ}

namespace Chain

theorem HasPorts.mono (h : HasPorts ⟨G,u,x,y⟩ D) (hs : G ⊆ H) :
    HasPorts ⟨H,v,x,y⟩ D := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨g,hg,?_⟩
  intro B R hb hd hr ha
  obtain ⟨A,hA,hw⟩ := he B R hb hd hr ha
  refine ⟨A,hA,?_⟩
  intro n hn hv
  obtain ⟨w,hw⟩ := hw n hn hv
  exact ⟨_,hw.mono hs⟩

theorem HasPorts.fixed (h : Run G x w y) (hv : BoundUpdates G L) (hd : d ≤ L)
    (hL : L ≤ D) (hm : w.length+1 ≤ D) (hn : 6 ≤ D) :
    HasPorts ⟨G,w,x,y⟩ D :=
  Flat.ports (Flat.fixed h) hv hd hL hm hn

theorem HasPorts.join (h : HasPorts ⟨G,u,x,y⟩ D) (g : HasPorts ⟨G,v,y,z⟩ E) :
    HasPorts ⟨G,u++v,x,z⟩ (D+E+1) := by
  classical
  obtain ⟨s,hs,hs'⟩ := h
  obtain ⟨t,ht,ht'⟩ := g
  refine ⟨s ∪ t,(Finset.card_union_le ..).trans (by omega),?_⟩
  intro B R hb hd hr ha
  have hp : 0 < B := by omega
  have h₁ := Nat.pow_le_pow_right hp (Nat.le_add_right D E)
  have h₂ := Nat.pow_le_pow_right hp (Nat.le_add_left E D)
  have hm : B^D+B^E ≤ B^(D+E+1) := by
    rw [pow_succ]
    exact (Nat.add_le_add h₁ h₂).trans (by rw [← mul_two];exact Nat.mul_le_mul_left _ hb)
  obtain ⟨A,hA⟩ := hs' B R hb (by omega) (by omega)
    (fun i hi => ha i (Finset.mem_union_left _ hi))
  obtain ⟨C,hC⟩ := ht' B R hb (by omega) (by omega)
    (fun i hi => ha i (Finset.mem_union_right _ hi))
  exact ⟨_,(hA.join hC).enlarge hm⟩

theorem port_join : PortJoin := fun _ _ _ _ _ _ _ _ h => h.join

end Chain
end VASS.Ordinary.Raw
