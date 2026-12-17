import Proofs.Upper.Chain.Visit

/-! Restore the chain with a single choice of the corrected inventory.
A bridge consumes no columns. Each visit consumes its own disjoint set. -/

namespace VASS.Ordinary.Central

variable {d : ℕ} {I : Type} [DecidableEq I] {C : I → List (Arc d)}
    {S : Finset I} {n m : I → ℕ} {G v : List (Arc d)}
    {x y z : Config d} {V K E : ℕ}

theorem Plan.execute (h : Plan G x C n V K E S v z)
    (hb : ∀ a ∈ G, ∀ j, (a.change j).natAbs ≤ V) (hu : Update C n m K E) :
    ∃ u z', Run G x u z' ∧ z'.pc = z.pc ∧ Balance x C m S v z' ∧
      u.length = v.length + edges C m S := by
  induction h with
  | start => exact ⟨[],x,.nil _,rfl,.start,by simp [edges]⟩
  | bridge h hr he ih =>
    obtain ⟨v,z',hv,hz,g,hl⟩ := ih
    obtain ⟨y',hy,hp,hg⟩ := change_bridge hb hu h.balance g hz hr he
    exact ⟨_,y',hv.append hy,hp,hg,by rw [List.length_append,List.length_append,hl];omega⟩
  | visit U h hd hs hp ht hw hc he hg ih =>
    obtain ⟨v,z',hv,hz,g,hl⟩ := ih
    obtain ⟨u,y',hy,hy',hm,hu'⟩ := change_visit hb hu h.balance g hz hd hs hp ht hw hc
      ((h.balance.visit hd).mpr he) hg
    refine ⟨_,y',hv.append hy,hy',hm,?_⟩
    rw [List.length_append,List.length_append,hl,hu',edges_union hd]
    omega

theorem Plan.restore (h : Plan G x C n V K E S v z)
    (hb : ∀ a ∈ G, ∀ j, (a.change j).natAbs ≤ V) (hu : Update C n m K E)
    (hz : z.pc = y.pc) (he : Balance x C m S v y) :
    ∃ w, Run G x w y ∧ w.length ≤ v.length + edges C (fun i => n i+K) S := by
  obtain ⟨w,z',hw,hz',hg,hl⟩ := h.execute hb hu
  have e : z' = y := by
    apply Config.eq (hz'.trans hz)
    intro i
    exact_mod_cast (hg i).trans (he i).symm
  subst z'
  exact ⟨w,hw,hl.trans_le (Nat.add_le_add_left (hu.cost S) _)⟩

end VASS.Ordinary.Central
