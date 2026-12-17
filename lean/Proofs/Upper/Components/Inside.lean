import Statements.Components
import Proofs.Upper.Access.Cycles

namespace VASS.Ordinary

variable {d : ℕ} {G w u : List (Arc d)} {a : Arc d} {p q r : ℕ}
    {x y z : Config d} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem SameComponent.self (G : List (Arc d)) (p : ℕ) : SameComponent G p p :=
  ⟨⟨_,.nil _⟩,⟨_,.nil _⟩⟩

theorem SameComponent.symm (h : SameComponent G p q) : SameComponent G q p := ⟨h.2,h.1⟩

theorem SameComponent.trans (h : SameComponent G p q) (h' : SameComponent G q r) :
    SameComponent G p r := ⟨h.1.trans h'.1,h'.2.trans h.2⟩

theorem Walk.transitive (h : Walk G p w q) :
    Relation.ReflTransGen (fun u v => ∃ a ∈ G, u = a.src ∧ v = a.dst) p q := by
  induction h with
  | nil => exact .refl
  | cons ha _ ih => exact .head ⟨_,ha,rfl,rfl⟩ ih

namespace Slot

noncomputable def inside (G : List (Arc d)) (r : ℕ) : List (Arc d) := by
  classical
  exact (G.filter fun a => decide (SameComponent G r a.src ∧ SameComponent G r a.dst)).dedup

theorem inside_mem : a ∈ inside G r ↔
    a ∈ G ∧ SameComponent G r a.src ∧ SameComponent G r a.dst := by
  simp [inside]

theorem inside_walk (h : Walk G p w q) (hp : SameComponent G r p) (hq : SameComponent G r q) :
    Walk (inside G r) p w q := by
  induction h with
  | nil => exact .nil _
  | @cons a w q ha hw ih =>
    have ht : SameComponent G r a.dst :=
      ⟨hp.1.trans ⟨_,.single ha⟩,ReachControl.trans ⟨_,hw⟩ hq.2⟩
    exact .cons (inside_mem.mpr ⟨ha,hp,ht⟩) (ih ht hq)

noncomputable def atPoint (G : List (Arc d)) (x : Config d) : Journey d :=
  ⟨inside G x.pc,[],x,x⟩

theorem atPoint_control (h : (atPoint G x).instanceOf.control p) : SameComponent G x.pc p := by
  rcases h with rfl | rfl | ⟨a,ha,rfl | rfl⟩
  · exact .self _ _
  · exact .self _ _
  · exact (inside_mem.mp ha).2.1
  · exact (inside_mem.mp ha).2.2

theorem atPoint_slot (G : List (Arc d)) (x : Config d) : Slot G (atPoint G x) := by
  refine ⟨.nil _,?_,fun _ ha => (inside_mem.mp ha).1,List.nodup_dedup _,
    fun _ ha hs ht => inside_mem.mpr ⟨ha,hs,ht⟩⟩
  intro p q hp hq
  have hs := atPoint_control hp
  have ht := atPoint_control hq
  obtain ⟨w,hw⟩ := hs.2.trans ht.1
  exact (inside_walk hw hs ht).transitive

end Slot
end VASS.Ordinary
