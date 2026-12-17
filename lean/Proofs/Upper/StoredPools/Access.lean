import Statements.StoredPools
import Proofs.Upper.VisitRule.Theorem
import Proofs.Upper.Committed.Pool

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d L V R B A n p q r : ℕ} {G H b w u t : List (Arc d)}
    {W F : Finset (Fin d)} {J : Journey d} {x y z : Config d} {i : Fin d}
    {f : ℕ → ℕ} {v : Stock d} {bs : List (List (Arc d))}

namespace StoredVisit

variable (h : StoredVisit G F f J L)
include h

theorem updates (hv : BoundUpdates G V) : BoundUpdates J.graph V :=
  fun a ha => hv (Travel.relabel f a) (h.project _ ha)

theorem legal (hw : Walk J.graph J.start.pc w q) : Legal F (marking J.start) w := by
  rintro u v rfl i hi
  obtain ⟨r,hu,_⟩ := hw.cut
  have hb : ReachControl J.graph J.finish.pc J.start.pc :=
    Instance.traffic h.strong (.inr (.inl rfl)) (.inl rfl)
  apply floor_of_visit h.run h.full hb _ r u hu
  intro c hc
  obtain ⟨p,hp⟩ := hc.1
  exact h.quiet _ _ hp i hi

theorem circuit (hb : Block J.graph W B b) (n : ℕ) :
    ∃ w t, Return J.graph F F (marking J.start) J.start.pc w ∧
      w.Perm (copies b n ++ t) ∧ t.length ≤ L*(2*L+1) := by
  obtain ⟨t,⟨ht,hc⟩,hl⟩ := short_tour h.strong h.length
  have hs := List.append_subset.mpr ⟨copies_subset hb.sub n,ht.subset⟩
  obtain ⟨w,hw,hp⟩ := euler_circuit _ _ _ (rooted ht hc) hs
    (fun _ ha => List.mem_append_right _ (hc ha)) ((hb.balanced.copies n).append ht.balanced)
  exact ⟨w,t,⟨hw,h.legal hw,h.quiet _ _ hw⟩,hp,hl⟩

theorem project_return (hw : Return J.graph F F (marking J.start) J.start.pc w) :
    Return G F F (marking J.start) (f J.start.pc) (w.map (Travel.relabel f)) :=
  ⟨hw.trace.map f (Travel.relabel f) h.project (fun _ => rfl) (fun _ => rfl),
    relabel_legal.mpr hw.legal,fun i hi => by rw [effect_relabel,hw.zero _ hi]⟩

theorem backed (hb : Block J.graph W (blockSize d L V) b) :
    Backed G W F (f J.start.pc) (marking J.start) (visitCap d L V) (liftRow (effect b)) := by
  have hi := relabel_block f (hb.mono (Nat.le_add_right _ (L*(2*L+1))))
  refine ⟨_,{hi with sub := ?_},by rw [effect_relabel],?_⟩
  · intro a ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (hi.sub ha)
    exact h.project c hc
  intro n
  obtain ⟨w,t,hw,hp,ht⟩ := h.circuit hb n
  have he := hp.map (Travel.relabel f)
  rw [List.map_append,copies_map] at he
  exact ⟨_,_,h.project_return hw,he,(List.length_map ..).le.trans (ht.trans (Nat.le_add_left ..))⟩

end StoredVisit
end VASS.Ordinary.Raw.Terminal
