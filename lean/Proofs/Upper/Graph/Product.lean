import Proofs.Upper.Graph.Address
import Proofs.Upper.Graph.Effects

/-! Exact simulation in both directions, including a path with no
edges and a target whose reading was not assumed to fit the store. -/

namespace VASS.Ordinary.Store

variable {d B : ℕ} {G w : List (Arc d)} {f : Row d} {a : Arc d} {x y z : Config d}

theorem InBox.start (h : InBox G f B x w) : (Linear.read f x.stock).natAbs ≤ B :=
  h [] w x rfl (.nil _)

theorem box_step (ha : a ∈ G) (hf : a.Fires x y) :
    InBox G f B x (a::w) ↔ (Linear.read f x.stock).natAbs ≤ B ∧ InBox G f B y w := by
  constructor
  · intro h
    refine ⟨h.start,fun u v z e g => ?_⟩
    exact h (a::u) v z (congrArg (List.cons a) e) (.cons ha hf g)
  · rintro ⟨hx,h⟩ (_|⟨b,u⟩) v z e g
    · cases g;exact hx
    · obtain ⟨rfl,he⟩ := List.cons.inj e
      cases g with
      | cons _ ht hg =>
        obtain rfl := hf.unique ht
        exact h u v z he hg

theorem forward (h : Run G x w y) (g : InBox G f B x w) :
    ∃ u, Run (product G f B) (liftConfig f B x) u (liftConfig f B y) ∧
      u.map (project B) = w := by
  induction h with
  | nil => exact ⟨_,.nil _,rfl⟩
  | @cons x y z a w ha hf _ ih =>
    obtain ⟨hx,hy⟩ := (box_step ha hf).mp g
    obtain ⟨u,hu,rfl⟩ := ih hy
    have he := hy.start
    rw [hf.reading] at he
    refine ⟨_,.cons (lift_mem ha hx he) ?_ hu,?_⟩
    · unfold liftConfig liftArc Arc.Fires
      simp only [hf.1,hf.2.1,hf.reading]
      exact ⟨trivial,trivial,hf.2.2⟩
    · rw [List.map_cons,project_lift hx he]

def forget (B : ℕ) (x : Config d) : Config d := ⟨control B x.pc,x.stock⟩

def Valid (f : Row d) (B : ℕ) (x : Config d) := value B x.pc = Linear.read f x.stock

theorem Valid.bound (h : Valid f B x) : (Linear.read f x.stock).natAbs ≤ B :=
  h ▸ value_bound B x.pc

theorem Valid.step (h : Valid f B x) (ha : a ∈ product G f B) (hf : a.Fires x y) :
    Valid f B y := by
  unfold Valid at *
  rw [hf.2.1,(edge_facts ha).2,← hf.1,h,hf.reading]

theorem forget_lift (h : (Linear.read f x.stock).natAbs ≤ B) :
    forget B (liftConfig f B x) = x := by
  simp [forget,liftConfig,control_pack _ h]

theorem backward (h : Run (product G f B) x w y) (g : Valid f B x) :
    Valid f B y ∧ Run G (forget B x) (w.map (project B)) (forget B y) ∧
      InBox G f B (forget B x) (w.map (project B)) := by
  induction h with
  | nil =>
    refine ⟨g,.nil _,?_⟩
    intro u v z e r
    have he := (List.append_eq_nil_iff.mp e.symm).1
    subst u
    cases r
    exact g.bound
  | @cons x y z a w ha hf _ ih =>
    obtain ⟨hz,he,hb⟩ := ih (g.step ha hf)
    have hm := (edge_facts ha).1
    have hp : (project B a).Fires (forget B x) (forget B y) :=
      ⟨congrArg (control B) hf.1,congrArg (control B) hf.2.1,hf.2.2⟩
    exact ⟨hz,.cons hm hp he,(box_step hm hp).mpr ⟨g.bound,hb⟩⟩

theorem product_correct : ProductCorrect := by
  intro d G f B x y w
  constructor
  · rintro ⟨h,g⟩
    exact ⟨g.start,forward h g⟩
  · rintro ⟨hx,u,hu,rfl⟩
    obtain ⟨hy,he,hb⟩ := backward hu (value_pack _ hx)
    have hye : (Linear.read f y.stock).natAbs ≤ B := hy.bound
    rw [forget_lift hx,forget_lift hye] at he
    rw [forget_lift hx] at hb
    exact ⟨he,hb⟩

end VASS.Ordinary.Store
