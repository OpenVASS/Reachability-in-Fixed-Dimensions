import Proofs.Implementation

/-! Renaming counters and using a program on a subtuple. -/

namespace VASS

variable {ι κ A B X : Type} {V : (X → ℕ) → Prop}
variable {f : ι → κ}

theorem fires_map {x y : Vec κ} (hf : Function.Injective f) (op : UnitOp ι) :
    (op.map f).Fires x y ↔
      op.Fires (x ∘ f) (y ∘ f) ∧ ∀ j, (¬ ∃ i, f i = j) → y j = x j := by
  cases op <;> simp only [UnitOp.map, UnitOp.Fires,Function.comp_apply] <;> constructor
  all_goals
    first
    | rintro ⟨⟨h,h'⟩,he⟩
      refine ⟨h,fun j hj => ?_⟩
      by_cases hj' : ∃ i, f i = j
      · obtain ⟨i,rfl⟩ := hj'
        exact h' i (fun e => hj (congrArg _ e))
      · exact he _ hj'
    | rintro ⟨h,h'⟩
      exact ⟨⟨h,fun j hj => h' _ (hf.ne hj)⟩, fun j hj => h' _ (fun h => hj ⟨_,h.symm⟩)⟩

theorem Program.project (hf : Function.Injective f) (p : Program ι) :
    Implements (fun x => x ∘ f) (p.map f).Run p.Run := by
  induction p with
  | empty => exact ⟨fun _ _ h => h,fun _ _ h => False.elim h⟩
  | skip => exact .skip _
  | act a =>
    refine ⟨fun _ _ h => ((fires_map hf a).mp h).1,?_⟩
    intro x z h
    let y := Function.extend f z x
    have e : y ∘ f = z := funext fun j => hf.extend_apply _ _ j
    refine ⟨y,(fires_map hf a).mpr ⟨?_,?_⟩,e⟩
    · rwa [e]
    · exact fun j hj => Function.extend_apply' _ _ _ hj
  | seq _ _ h h' => exact h.seq h'
  | alt _ _ h h' => exact h.alt h'
  | star _ h => exact h.star

theorem Program.frame (hf : Function.Injective f) (p : Program ι) {x y : Vec κ}
    (h : (p.map f).Run x y) (j : κ) (hj : ¬ ∃ i, f i = j) : y j = x j := by
  induction p generalizing x y with
  | empty => exact False.elim h
  | skip => exact congrFun (Eq.symm h) _
  | act a => exact ((fires_map hf a).mp h).2 j hj
  | seq p q hp hq =>
    obtain ⟨z,h,h'⟩ := h
    exact (hq h').trans (hp h)
  | alt p q hp hq =>
    rcases h with h | h
    · exact hp h
    · exact hq h
  | star p hp =>
    change Relation.ReflTransGen (p.map f).Run x y at h
    induction h with
    | refl => rfl
    | tail _ step ih => exact (hp step).trans ih

def pairRead (a : Vec ι → A) (b : Vec κ → B) (v : Vec (ι ⊕ κ)) : A × B :=
  (a (v ∘ Sum.inl),b (v ∘ Sum.inr))

def Action.tensor (p : Action A) (q : Action B) : Action (A × B) :=
  fun x y => p x.1 y.1 ∧ q x.2 y.2

def Action.left (B : Type) (p : Action A) := p.tensor (Eq (α := B))
def Action.right (A : Type) (p : Action B) := Action.tensor (Eq (α := A)) p

namespace Writes

variable {a : Vec ι → A} {b : Vec κ → B} {p : X → Action A} {q : X → Action B}

theorem map (h : Writes V a p) (hf : Function.Injective f) :
    Writes V (fun v => a (v ∘ f)) p := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨_,hc.map f,fun x => ((c x).project hf).trans (he x)⟩

theorem left (b : Vec κ → B) (h : Writes V a p) :
    Writes V (pairRead a b) (fun x => (p x).left B) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨_,hc.map Sum.inl,fun x => ?_⟩
  have hf : Function.Injective (Sum.inl : ι → ι ⊕ κ) := fun _ _ h => Sum.inl.inj h
  have hi := ((c x).project hf).trans (he x)
  have heq : ∀ ⦃r s⦄, ((c x).map (Sum.inl : ι → ι ⊕ κ)).Run r s →
      b (r ∘ Sum.inr) = b (s ∘ Sum.inr) :=
    fun r s h => congrArg b (funext fun j => ((c x).frame hf h (.inr j) (by simp)).symm)
  refine ⟨fun _ _ h => ⟨hi.sound h,heq h⟩,?_⟩
  rintro r ⟨y,z⟩ ⟨h, hz⟩
  obtain ⟨s,hs,hy⟩ := hi.full h
  exact ⟨s,hs,Prod.ext hy ((heq hs).symm.trans hz)⟩

theorem right (a : Vec ι → A) (h : Writes V b q) :
    Writes V (pairRead a b) (fun x => Action.right A (q x)) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨_,hc.map Sum.inr,fun x => ?_⟩
  have hf : Function.Injective (Sum.inr : κ → ι ⊕ κ) := fun _ _ h => Sum.inr.inj h
  have hi := ((c x).project hf).trans (he x)
  have heq : ∀ ⦃r s⦄, ((c x).map (Sum.inr : κ → ι ⊕ κ)).Run r s →
      a (r ∘ Sum.inl) = a (s ∘ Sum.inl) :=
    fun r s h => congrArg a (funext fun j => ((c x).frame hf h (.inl j) (by simp)).symm)
  refine ⟨fun _ _ h => ⟨heq h,hi.sound h⟩,?_⟩
  rintro r ⟨y,z⟩ ⟨hy,h⟩
  obtain ⟨s,hs,hz⟩ := hi.full h
  exact ⟨s,hs,Prod.ext ((heq hs).symm.trans hy) hz⟩

theorem tensor (h : Writes V a p) (h' : Writes V b q) :
    Writes V (pairRead a b) (fun x => (p x).tensor (q x)) := by
  apply ((h.left b).seq (h'.right a)).congr
  rintro x ⟨u,v⟩ ⟨s,t⟩
  constructor
  · rintro ⟨⟨m,n⟩,⟨hm,hn⟩,hs,ht⟩
    change m = s at hs
    change v = n at hn
    subst m; subst n
    exact ⟨hm,ht⟩
  · rintro ⟨h,h'⟩
    exact ⟨(s,v),⟨h,rfl⟩,rfl,h'⟩

end Writes
end VASS
