import Statements.MarkSchedule
import Proofs.Upper.CompleteSections.Theorem

/-! Cut at every occurrence of a chosen mark. The initial word and each open gap have lost this mark. -/

namespace VASS.Linear.Greedy.Marks

variable {X A I : Type} {mark : X → Finset A} {label : A → List X → I} {a : A}
    {k h n j r m b : ℕ} {w u v t : List X} {x : X} {gs hs : List (List X)}
    {S : Finset I} {D : Finset A}

theorem cut_gaps (mark : X → Finset A) (a : A) (w : List X) :
    ∃ u gs, w = u++gs.flatten ∧ Absent mark a u ∧ Marked mark a gs := by
  classical
  induction w with
  | nil => exact ⟨[],[],rfl,by simp [Absent],by simp [Marked]⟩
  | cons x w ih =>
    obtain ⟨u,gs,rfl,hu,hg⟩ := ih
    by_cases hx : a ∈ mark x
    · refine ⟨[],(x::u)::gs,rfl,by simp [Absent],?_⟩
      intro g hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨x,u,rfl,hx,hu⟩
      exact hg _ hm
    refine ⟨x::u,gs,rfl,?_,hg⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    exact hu y hy

theorem Only.erase [DecidableEq A] (h : Only mark D w) (ha : Absent mark a w) :
    Only mark (D.erase a) w :=
  fun x hx _ hb => Finset.mem_erase.mpr ⟨fun he => ha x hx (he ▸ hb),h _ hx hb⟩

theorem Only.part (h : Only mark D w) (hs : u ⊆ w) : Only mark D u :=
  fun x hx => h x (hs hx)

theorem Only.gap (h : Only mark D gs.flatten) (hg : u ∈ gs) : Only mark D u :=
  h.part (fun _ hx => List.mem_flatten.mpr ⟨_,hg,hx⟩)

def Ready (mark : X → Finset A) (D : Finset A) (a : A) (gs : List (List X)) :=
  Marked mark a gs ∧ Only mark D gs.flatten

theorem Ready.part (h : Ready mark D a gs) (hsub : hs ⊆ gs) : Ready mark D a hs := by
  refine ⟨fun g hg => h.1 _ (hsub hg),?_⟩
  apply h.2.part
  intro y hy
  obtain ⟨g,hg,hy⟩ := List.mem_flatten.mp hy
  exact List.mem_flatten.mpr ⟨g,hsub hg,hy⟩

theorem on_gap (g : Gap mark a w) (hw : Only mark D w)
    (h : ∀ u, Only mark D u → Absent mark a u → Schedule mark label k u n) :
    Schedule mark label k w (n+1) := by
  obtain ⟨x,t,rfl,_,ht⟩ := g
  rw [Nat.add_comm]
  exact .join (.single x) (h t (hw.part (List.tail_subset (x::t))) ht)

end VASS.Linear.Greedy.Marks
