import Statements.Reduction

namespace VASS

abbrev Action (S : Type) := S → S → Prop

namespace Action

variable {S T : Type}

def seq (p q : Action S) : Action S := fun x z => ∃ y, p x y ∧ q y z
def alt (p q : Action S) : Action S := fun x y => p x y ∨ q x y
abbrev star (p : Action S) := Relation.ReflTransGen p

def rep (p : Action S) : ℕ → Action S
  | 0 => Eq
  | n+1 => seq p (rep p n)

def bounded (p : Action S) (n : ℕ) : Action S :=
  fun x y => ∃ j ≤ n, rep p j x y

theorem rep_add (p : Action S) (m n : ℕ) (x y : S) :
    p.rep (m+n) x y ↔ ∃ z, p.rep m x z ∧ p.rep n z y := by
  induction m generalizing x with
  | zero => simp [rep]
  | succ m ih =>
    rw [Nat.succ_add, rep, rep]
    simp only [seq, ih]
    constructor
    · rintro ⟨a, h, z, ha, hz⟩
      exact ⟨z, ⟨a,h,ha⟩, hz⟩
    · rintro ⟨z, ⟨a,h,ha⟩, hz⟩
      exact ⟨a,h,z,ha,hz⟩

theorem star_iff {p : Action S} {x y : S} : p.star x y ↔ ∃ n, p.rep n x y := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0,rfl⟩
    | head h _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1,_,h,hn⟩
  · rintro ⟨n,h⟩
    induction n generalizing x with
    | zero => change x = y at h; subst y; exact .refl
    | succ n ih =>
      obtain ⟨z,h,hz⟩ := h
      exact .head h (ih hz)

theorem invariant {p : Action S} {P : S → Prop}
    (h : ∀ ⦃x y⦄, p x y → P x → P y) {x y : S} (e : p.star x y) (hx : P x) : P y := by
  induction e with
  | refl => exact hx
  | tail _ step ih => exact h step ih

theorem liftStar {p : Action S} {q : Action T} (f : S → T)
    (h : ∀ ⦃x y⦄, p x y → q (f x) (f y)) {x y} (e : p.star x y) :
    q.star (f x) (f y) := e.lift f fun _ _ hxy => h hxy

end Action

namespace Program

variable {ι : Type}

def Run : Program ι → Action (Vec ι)
  | empty => fun _ _ => False
  | skip => Eq
  | act a => a.Fires
  | seq p q => p.Run.seq q.Run
  | alt p q => p.Run.alt q.Run
  | star p => p.Run.star

theorem run_copies (p : Program ι) (n : ℕ) : (p.copies n).Run = p.Run.rep n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, Run, ih, Action.rep]

theorem run_bounded (p : Program ι) (n : ℕ) :
    ((alt skip p).copies n).Run = p.Run.bounded n := by
  funext x y
  apply propext
  induction n generalizing x with
  | zero => simp [copies, Run, Action.bounded, Action.rep]
  | succ n ih =>
    rw [copies, Run, Run, Run]
    constructor
    · rintro ⟨z, (rfl | h), hz⟩
      · obtain ⟨j,hj,h⟩ := (ih _).mp hz
        exact ⟨j, Nat.le_succ_of_le hj,h⟩
      · obtain ⟨j,hj,h'⟩ := (ih _).mp hz
        exact ⟨j+1, Nat.succ_le_succ hj, z,h,h'⟩
    · rintro ⟨_ | j,hj,h⟩
      · exact ⟨x,.inl rfl,(ih _).mpr ⟨0,Nat.zero_le _,h⟩⟩
      · obtain ⟨z,h,hz⟩ := h
        exact ⟨z,.inr h,(ih _).mpr ⟨j,Nat.le_of_succ_le_succ hj,hz⟩⟩

end Program
end VASS
