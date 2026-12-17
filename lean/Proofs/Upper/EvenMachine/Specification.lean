import Proofs.Upper.EvenMachine.Size

namespace VASS.Ordinary.EvenMachine

variable {d q r : ℕ} {M : Transducer q r} {w v : Word} {t : ℕ}

theorem output_length (h : M.prints w v t) : v.length ≤ t := by
  have growth (x : Transducer.Config q r) :
      (M.next x).output.length ≤ x.output.length + 1 := by
    unfold Transducer.next
    cases M.action x with
    | none => exact Nat.le_succ _
    | some a =>
      cases e : a.emit <;> simp [e]
  have hlen (s : ℕ) : (M.next^[s] (M.initial w)).output.length ≤ s := by
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact (growth _).trans (Nat.succ_le_succ ih)
  rw [← h.2]
  exact hlen t

theorem unit_instance (G : Graph (Fin d)) : unitInstance (ordinaryInstance G) := by
  refine ⟨fun _ => ⟨rfl,rfl⟩,?_⟩
  intro a ha
  obtain ⟨⟨s,o,t⟩,_,rfl⟩ := List.mem_map.mp ha
  cases o with
  | inc i => exact ⟨i,by simp [Edge.arc,UnitOp.change],fun j h => by simp [Edge.arc,UnitOp.change,h]⟩
  | dec i => exact ⟨i,by simp [Edge.arc,UnitOp.change],fun j h => by simp [Edge.arc,UnitOp.change,h]⟩

theorem canonical_reductions : CanonicalReductions := by
  intro d hd _ L hL
  have hk : 3 ≤ d/2 := by omega
  obtain ⟨i,p,hp,he⟩ := lower_bound d hd L (hL.inClass hk)
  obtain ⟨q,r,c,T,hT⟩ := pack_reduction hk i hp
  refine ⟨fun w => ordinaryInstance ((p w).graph i),q,r,c,T,fun w => ?_⟩
  exact ⟨hT w,output_length (hT w),unit_instance _,(he w).trans (ordinary_iff _)⟩

end VASS.Ordinary.EvenMachine

namespace VASS.Ordinary

open EvenMachine

theorem even_specification : EvenSpecification :=
  ⟨even_complete,code_properties,uniform_bounds,uniform_tape,fixed_tape,canonical_reductions⟩

end VASS.Ordinary
