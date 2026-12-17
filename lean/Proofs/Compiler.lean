import Proofs.Relations

/-!
Correctness of the expansion to ordinary VASS edges. In the reverse
direction we annotate *every* vertex, including all intermediate states of
the increment/decrement links. Thus a proof at program boundaries applies
to arbitrary paths of the emitted graph.
-/

namespace VASS.Program

open Relation State

variable {ι : Type} {G H : Graph ι} {i : ι} {u v : State} {x y : Vec ι}

private abbrev Path (G : Graph ι) (u : State) (x : Vec ι) (v : State) (y : Vec ι) :=
  ReflTransGen (Step G) (u,x) (v,y)

private theorem embed (f : State → State) (e : Path G u x v y)
    (h : ∀ a ∈ rename f G, a ∈ H) : Path H (f u) x (f v) y := by
  refine e.lift (fun t => (f t.1,t.2)) ?_
  rintro ⟨s,a⟩ ⟨t,b⟩ ⟨op,ho,hf⟩
  exact ⟨op,h _ (List.mem_map.mpr ⟨⟨s,op,t⟩,ho,rfl⟩),hf⟩

private theorem wirePath (n : ℕ) (i : ι) (u v : State) (x : Vec ι)
    (h : ∀ a ∈ link i n u v, a ∈ G) : Path G u x v x := by
  classical
  let y := Function.update x i (x i + 1)
  have he : (UnitOp.inc i).Fires x y := by
    refine ⟨by simp [y], fun j hj => ?_⟩
    simp [y,hj]
  have hd : (UnitOp.dec i).Fires y x := ⟨he.1,fun j hj => (he.2 j hj).symm⟩
  exact .tail (.single (b := (wire n,y)) ⟨.inc i,h _ (by simp [link]),he⟩)
    ⟨.dec i,h _ (by simp [link]),hd⟩

private theorem run_path (p : Program ι) (i : ι) (e : p.Run x y) :
    Path (p.graph i) entry x exit y := by
  induction p generalizing x y with
  | empty => exact False.elim e
  | skip =>
    change x = y at e
    subst y
    exact wirePath 0 i _ _ _ (fun _ h => h)
  | act a => exact .single ⟨a, by simp [graph], e⟩
  | seq p q hp hq =>
    obtain ⟨z,a,b⟩ := e
    rw [graph]
    refine (wirePath 0 i entry (left entry) x ?_).trans
      ((embed left (hp a) ?_).trans ((wirePath 1 i (left exit) (right entry) z ?_).trans
        ((embed right (hq b) ?_).trans (wirePath 2 i (right exit) exit y ?_))))
    all_goals intro a ha; simp only [List.mem_append,ha, true_or, or_true]
  | alt p q hp hq =>
    rw [graph]
    rcases e with e | e
    · refine (wirePath 0 i entry (left entry) x ?_).trans
        ((embed left (hp e) ?_).trans (wirePath 1 i (left exit) exit y ?_))
      all_goals intro a ha; simp only [List.mem_append,ha, true_or, or_true]
    · refine (wirePath 2 i entry (right entry) x ?_).trans
        ((embed right (hq e) ?_).trans (wirePath 3 i (right exit) exit y ?_))
      all_goals intro a ha; simp only [List.mem_append,ha, true_or, or_true]
  | star p hp =>
    rw [graph]
    change ReflTransGen p.Run x y at e
    refine (wirePath 0 i entry (right entry) x ?_).trans
      (ReflTransGen.trans ?_ (wirePath 1 i (right entry) exit y ?_))
    · intro a ha; simp only [List.mem_append,ha, true_or, or_true]
    · induction e with
      | refl => exact .refl
      | @tail z y _ h ih =>
        refine ih.trans ((wirePath 2 i (right entry) (left entry) z ?_).trans
          ((embed left (hp h) ?_).trans (wirePath 3 i (left exit) (right entry) y ?_)))
        all_goals intro a ha; simp only [List.mem_append,ha, true_or, or_true]
    · intro a ha; simp only [List.mem_append,ha, true_or, or_true]

private abbrev Pred (ι : Type) := Vec ι → Prop
private abbrev Annotation (ι : Type) := State → Pred ι

private def Closed (G : Graph ι) (I : Annotation ι) :=
  ∀ e ∈ G, ∀ ⦃x y⦄, e.op.Fires x y → I e.src x → I e.dst y

private theorem closed_app {I : Annotation ι} (h : Closed G I) (h' : Closed H I) :
    Closed (G ++ H) I := by
  intro a ha x y e hx
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha e hx
  · exact h' a ha e hx

private theorem closed_rename {I : Annotation ι} {f : State → State}
    (h : Closed G (I ∘ f)) : Closed (rename f G) I := by
  intro a ha x y e hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b hb e hx

private def raised (i : ι) (P : Pred ι) : Pred ι :=
  fun y => ∃ x, P x ∧ (UnitOp.inc i).Fires x y

private theorem closed_link {I : Annotation ι} {n : ℕ}
    (hw : I (wire n) = raised i (I u)) (h : ∀ x, I u x → I v x) :
    Closed (link i n u v) I := by
  intro a ha x y e hx
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · change I (wire n) y
    rw [hw]
    exact ⟨x,hx,e⟩
  · change I (wire n) x at hx
    rw [hw] at hx
    obtain ⟨z,hz,hf⟩ := hx
    change (UnitOp.dec i).Fires x y at e
    have : z = y := by
      funext j
      by_cases hj : j = i
      · subst j; exact Nat.succ.inj (hf.1.symm.trans e.1)
      · exact (hf.2 j hj).symm.trans (e.2 j hj).symm
    subst z
    exact h y hz

private def label (i : ι) (P Q : Pred ι) (L R : Annotation ι)
    (A B C D : Pred ι) : Annotation ι
  | entry => P
  | exit => Q
  | left v => L v
  | right v => R v
  | wire 0 => raised i A
  | wire 1 => raised i B
  | wire 2 => raised i C
  | wire _ => raised i D

private theorem annotate (p : Program ι) (i : ι) (P Q : Pred ι)
    (h : ∀ ⦃x y⦄, p.Run x y → P x → Q y) :
    ∃ I, I entry = P ∧ I exit = Q ∧ Closed (p.graph i) I := by
  induction p generalizing P Q with
  | empty =>
    exact ⟨label i P Q (fun _ => P) (fun _ => P) P P P P, rfl,rfl,by simp [Closed,graph]⟩
  | skip =>
    exact ⟨label i P Q (fun _ => P) (fun _ => P) P P P P, rfl,rfl,
      closed_link rfl fun _ => h rfl⟩
  | act a =>
    refine ⟨label i P Q (fun _ => P) (fun _ => P) P P P P, rfl,rfl,?_⟩
    intro e he x y hf hx
    simp only [graph,List.mem_singleton] at he
    subst e
    exact h hf hx
  | seq p q hp hq =>
    let M : Pred ι := fun z => ∃ x, P x ∧ p.Run x z
    obtain ⟨L,le,lx,cl⟩ := hp P M fun x _ e hx => ⟨x,hx,e⟩
    obtain ⟨R,re,rx,cr⟩ := hq M Q (by
      rintro z y e ⟨x,hx,hz⟩
      exact h ⟨z,hz,e⟩ hx)
    refine ⟨label i P Q L R P M Q Q, rfl,rfl,?_⟩
    rw [graph]
    refine closed_app (closed_app (closed_app (closed_app (closed_rename cl)
      (closed_rename cr)) (closed_link rfl ?_)) (closed_link ?_ ?_)) (closed_link ?_ ?_)
    all_goals simp [label,le,lx,re,rx]
  | alt p q hp hq =>
    obtain ⟨L,le,lx,cl⟩ := hp P Q fun _ _ e => h (.inl e)
    obtain ⟨R,re,rx,cr⟩ := hq P Q fun _ _ e => h (.inr e)
    refine ⟨label i P Q L R P Q P Q,rfl,rfl,?_⟩
    rw [graph]
    refine closed_app (closed_app (closed_app (closed_app (closed_app (closed_rename cl)
      (closed_rename cr)) (closed_link rfl ?_)) (closed_link ?_ ?_)) (closed_link rfl ?_))
      (closed_link ?_ ?_)
    all_goals simp [label,le,lx,re,rx]
  | star p hp =>
    let M : Pred ι := fun z => ∃ x, P x ∧ p.Run.star x z
    obtain ⟨L,le,lx,cl⟩ := hp M M (by
      rintro z y e ⟨x,hx,hz⟩
      exact ⟨x,hx,hz.tail e⟩)
    let I := label i P Q L (fun _ => M) P M M M
    refine ⟨I, rfl,rfl,?_⟩
    rw [graph]
    refine closed_app (closed_app (closed_app (closed_app (closed_rename cl)
      (closed_link rfl ?_)) (closed_link rfl ?_)) (closed_link rfl ?_)) (closed_link ?_ ?_)
    · exact fun z hz => ⟨z,hz,.refl⟩
    · rintro z ⟨x,hx,hz⟩
      exact h hz hx
    all_goals simp [I,label,le,lx]

theorem graph_iff (p : Program ι) (i : ι) :
    ReflTransGen (Step (p.graph i)) (entry,x) (exit,y) ↔ p.Run x y := by
  refine ⟨fun e => ?_,run_path p i⟩
  obtain ⟨I,he,hx,cl⟩ := annotate p i (Eq x) (p.Run x) (by
    rintro a b h rfl
    exact h)
  have hc : ∀ ⦃s t⦄, Step (p.graph i) s t → I s.1 s.2 → I t.1 t.2 := by
    rintro ⟨u,a⟩ ⟨v,b⟩ ⟨op,ho,hf⟩ ha
    exact cl ⟨u,op,v⟩ ho hf ha
  have H : I exit y := Action.invariant (P := fun t => I t.1 t.2) hc e
    (show I entry x from by rw [he])
  rwa [hx] at H

end VASS.Program
