import Proofs.Upper.Raw.Theorem
import Proofs.Upper.VisitRule.Relative
import Proofs.Upper.Preparation.Theorem
import Proofs.Upper.Eliminate.Restore

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

def Silent (G : List (Arc d)) (i : Fin d) :=
  ∀ c, SimpleCycle G c → effect c i = 0

theorem Silent.reverse (h : Silent G i) : Silent (back G) i := by
  intro c hc
  obtain ⟨p,hp⟩ := hc.1
  have he := hp.reverse
  rw [back_back] at he
  have := he.inactive h
  rwa [effect_back,neg_eq_zero] at this

theorem back_subset (hs : G ⊆ w) : back G ⊆ back w :=
  List.map_subset _ (fun _ he => List.mem_reverse.mpr (hs (List.mem_reverse.mp he)))

theorem visited (hw : Run G x w y) (hs : G ⊆ w) (hh : ReachControl G x.pc q) :
    ∃ u v z, w = u ++ v ∧ Run G x u z ∧ z.pc = q := by
  obtain ⟨t,h⟩ := hh
  have hq : q = x.pc ∨ ∃ a ∈ G, a.dst = q := by
    generalize x.pc = p at h ⊢
    induction h with
    | nil => exact .inl rfl
    | cons ha _ ih =>
      rcases ih with rfl | he
      · exact .inr ⟨_,ha,rfl⟩
      · exact .inr he
  rcases hq with rfl | ⟨a,ha,rfl⟩
  · exact ⟨[],_,x,rfl,.nil _,rfl⟩
  obtain ⟨u,v,rfl⟩ := List.append_of_mem (hs ha)
  obtain ⟨z,hu,hv⟩ := hw.cut
  cases hv with
  | cons _ hf _ =>
    exact ⟨u ++ [a],v,_,by simp,hu.append (.single ha hf),hf.2.1⟩

theorem floor_of_visit (hw : Run G x w y) (hs : G ⊆ w) (hr : ReachControl G y.pc x.pc)
    (h : Silent G i) : Floor G x i := by
  apply potential_floor G x i h
  intro q hq
  obtain ⟨u,v,z,rfl,hu,rfl⟩ := visited hw hs hq
  refine ⟨ReachControl.trans ⟨_,(hw.cut_unique hu).walk⟩ hr,u,hu.walk,?_⟩
  rw [← hu.effect_eq]
  exact Int.natCast_nonneg _

theorem floor_clip (hx : Floor G x i) (hi : Silent G i)
    (hl : G.length ≤ b) (hv : BoundUpdates G b)
    {a : Stocking d} (ha : min (x.stock i) (2*b*b) ≤ a i) :
    Floor G (atStock x a) i := by
  intro q u hu
  obtain ⟨r,cs,hr,hn,hc,hp⟩ := cycle_erasure _ _ _ _ hu
  have hz : effect cs.flatten i = 0 := by
    clear hp
    induction cs with
    | nil => simp
    | cons c cs ih =>
      rw [List.flatten_cons,effect_append,hi _ (hc _ List.mem_cons_self),
        ih (fun _ h => hc _ (List.mem_cons_of_mem _ h)),add_zero]
  have he := (effect_bound hr.subset i b (fun _ hm => hv _ hm i)).trans
    (Nat.mul_le_mul_right _ ((hr.length_le hn.of_append_left).trans hl))
  rw [effect_perm hp,effect_append,hz,add_zero]
  have := hx _ _ hr
  rw [mul_assoc] at ha
  change 0 ≤ (a i : ℤ) + effect r i
  omega

theorem limit_cost (hw : Run G x w y) (he : Limited G x w i B) :
    ∀ u v, w = u ++ v → (cost (Eliminate.unit i) u).natAbs ≤ B := by
  rintro u v rfl
  obtain ⟨z,hu,_⟩ := hw.cut
  have := he _ _ _ rfl hu
  have := he [] _ _ rfl (.nil _)
  rw [cost,Eliminate.pair_unit]
  have := hu.effect_eq i
  omega

end VASS.Ordinary.Raw
