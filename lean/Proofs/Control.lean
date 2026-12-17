import Proofs.Meter

/-! State elimination for finite graphs of costed instructions. Eliminating
the fixed source control has constant cost with respect to the input word. -/

namespace VASS.Control

variable {Q : Type} [DecidableEq Q] {X : Type} {V : (X → ℕ) → Prop} {r : ℕ}

abbrev Table (Q : Type) := Q → Q → Cost

def via (R : Table Q) (v i j : Q) : Cost :=
  ((R i v).seq (R v v).star).seq (R v j)

def extend (R : Table Q) (v i j : Q) : Cost := (R i j).alt (via R v i j)

def close (R : Table Q) : List Q → Table Q
  | [] => fun i j => if i = j then (R i j).alt Cost.ident else R i j
  | v::l => extend (close R l) v

theorem sim_close {R : Table Q} (h : ∀ i j, Sim V r (fun _ => R i j))
    (l : List Q) (i j : Q) : Sim V r (fun _ => close R l i j) := by
  induction l generalizing i j with
  | nil =>
    by_cases he : i = j
    · simp only [close,if_pos he]; exact (h i j).alt Sim.id
    · simp only [close,if_neg he]; exact h i j
  | cons v l ih => exact (ih i j).alt (((ih i v).seq (ih v v).star).seq (ih v j))

variable {R : Table Q} {i j k v : Q} {a b c : Pair} {s t : ℕ}

theorem close_edge (l : List Q) (e : R i j a b s) : close R l i j a b s := by
  induction l with
  | nil =>
    simp only [close]
    split
    · exact .inl e
    · exact e
  | cons _ _ ih => exact .inl ih

theorem close_refl (l : List Q) (i : Q) (a : Pair) : close R l i i a a 0 := by
  induction l with
  | nil =>
    simp only [close]
    exact .inr ⟨rfl,rfl⟩
  | cons _ _ ih => exact .inl ih

def Joins (R : Table Q) (j : Q) : Prop :=
  ∀ ⦃i k a b c s t⦄, R i j a b s → R j k b c t → R i k a c (s+t)

omit [DecidableEq Q] in
theorem via_iff :
    via R v i j a b s ↔ ∃ x y u w n,
    R i v a x u ∧ (R v v).star x y w ∧ R v j y b n ∧ s = u+w+n := by
  constructor
  · rintro ⟨y,z,n,⟨x,u,w,e,f,rfl⟩,g,rfl⟩
    exact ⟨x,y,u,w,n,e,f,g,rfl⟩
  · rintro ⟨x,y,u,w,n,e,f,g,rfl⟩
    exact ⟨y,_,n,⟨x,u,w,e,f,rfl⟩,g,rfl⟩

omit [DecidableEq Q] in
theorem join_new (R : Table Q) (v : Q) : Joins (extend R v) v := by
  intro i k a b c s t e f
  apply Or.inr
  rw [via_iff]
  rcases e with e | e <;> rcases f with f | f
  · exact ⟨b,b,s,0,t,e,.refl,f,rfl⟩
  · obtain ⟨x,y,u,w,n,g,h,l,rfl⟩ := via_iff.mp f
    exact ⟨b,y,s,u+w,n,e,(Cost.star.single g).trans h,l,by omega⟩
  · obtain ⟨x,y,u,w,n,g,h,l,rfl⟩ := via_iff.mp e
    exact ⟨x,b,u,w+n,t,g,.tail h l,f,by omega⟩
  · obtain ⟨x,y,u,w,n,g,h,l,rfl⟩ := via_iff.mp e
    obtain ⟨x',y',u',w',n',g',h',l',rfl⟩ := via_iff.mp f
    exact ⟨x,y',u,_,n',g,((h.tail l).tail g').trans h',l',by omega⟩

omit [DecidableEq Q] in
theorem join_old (v : Q) (h : Joins R j) : Joins (extend R v) j := by
  intro i k a b c s t e f
  rcases e with e | e <;> rcases f with f | f
  · exact .inl (h e f)
  · obtain ⟨x,y,u,w,n,g,d,l,rfl⟩ := via_iff.mp f
    exact .inr (via_iff.mpr ⟨x,y,_,w,n,h e g,d,l,by omega⟩)
  · obtain ⟨x,y,u,w,n,g,d,l,rfl⟩ := via_iff.mp e
    exact .inr (via_iff.mpr ⟨x,y,u,w,_,g,d,h l f,by omega⟩)
  · obtain ⟨x,y,u,w,n,g,d,l,rfl⟩ := via_iff.mp e
    obtain ⟨x',y',u',w',n',g',d',l',rfl⟩ := via_iff.mp f
    exact .inr (via_iff.mpr ⟨x,y',u,_,n',g,(d.tail (h l g')).trans d',l',by omega⟩)

theorem close_join {l : List Q} (hj : j ∈ l) : Joins (close R l) j := by
  induction l with
  | nil => simp at hj
  | cons v l ih =>
    rw [close]
    rcases List.mem_cons.mp hj with rfl | hj
    · exact join_new _ _
    · exact join_old _ (ih hj)

/-- Any reflexive and compositional interpretation of the edge costs
is valid on the state-eliminated program. -/
theorem close_sound {P : Table Q} (edge : ∀ ⦃i j a b n⦄, R i j a b n → P i j a b n)
    (refl : ∀ i a, P i i a a 0) (join : ∀ i, Joins P i) {l : List Q}
    (e : close R l i j a b s) : P i j a b s := by
  induction l generalizing i j a b s with
  | nil =>
    rw [close] at e
    split at e
    · next he =>
        subst j
        rcases e with e | ⟨rfl,rfl⟩
        · exact edge e
        · exact refl _ _
    · exact edge e
  | cons v l ih =>
    rcases e with e | e
    · exact ih e
    obtain ⟨x,y,u,w,n,g,d,h,rfl⟩ := via_iff.mp e
    have hh : P v v x y w := by
      clear e g h
      induction d with
      | refl => exact refl _ _
      | tail _ step hi => exact join _ hi (ih step)
    exact join _ (join _ (ih g) hh) (ih h)

end VASS.Control
