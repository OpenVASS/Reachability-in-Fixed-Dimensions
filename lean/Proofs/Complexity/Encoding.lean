import Statements.Hardness

/-! No ambiguity is introduced by encoding a graph as a natural number. -/

namespace VASS

theorem State.number_inj : Function.Injective State.number := by
  intro u
  induction u with
  | entry => intro v;cases v <;> simp only [number] <;> intro <;> first | rfl | omega
  | exit => intro v;cases v <;> simp only [number] <;> intro <;> first | rfl | omega
  | wire i => intro v;cases v <;> simp only [number,wire.injEq] <;> omega
  | left v ih =>
    intro w
    cases w <;> simp only [number,left.injEq] <;> intro h
    all_goals first | omega | exact ih (by omega)
  | right v ih =>
    intro w
    cases w <;> simp only [number,right.injEq] <;> intro h
    all_goals first | omega | exact ih (by omega)

theorem UnitOp.number_inj (d : ℕ) : Function.Injective (UnitOp.number (d := d)) := by
  intro u v
  cases u <;> cases v <;> simp only [number,inc.injEq,dec.injEq] <;> omega

theorem fields_inj (d : ℕ) : Function.Injective (fields (d := d)) := by
  intro G
  induction G with
  | nil => intro H;cases H <;> simp [fields]
  | cons a g ih =>
    rintro (_|⟨b,h⟩) e
    · simp [fields] at e
    · change a.src.number :: a.op.number :: a.dst.number :: fields g =
        b.src.number :: b.op.number :: b.dst.number :: fields h at e
      simp only [List.cons.injEq] at e
      obtain ⟨hs,ho,ht,hg⟩ := e
      have e₁ := State.number_inj hs
      have e₂ := UnitOp.number_inj _ ho
      have e₃ := State.number_inj ht
      cases a; cases b
      simp only [Edge.mk.injEq,List.cons.injEq]
      exact ⟨⟨e₁,e₂,e₃⟩,ih hg⟩

private theorem unary_eq {n m : ℕ} {a b : Word}
    (h : List.replicate n false ++ true::a = List.replicate m false ++ true::b) :
    n = m ∧ a = b := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl,(List.cons.inj h).2⟩
    | succ m => simp [List.replicate_succ] at h
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at h
      obtain ⟨he,hg⟩ := ih (List.cons.inj h).2
      exact ⟨congrArg Nat.succ he,hg⟩

private theorem chunks_inj : Function.Injective
    (fun a : List ℕ => a.flatMap fun n => List.replicate n false ++ [true]) := by
  intro a
  induction a with
  | nil => intro b;cases b <;> simp
  | cons n a ih =>
    rintro (_|⟨m,b⟩) e
    · simp at e
    · simp only [List.flatMap_cons,List.append_assoc,List.singleton_append] at e
      obtain ⟨rfl,h⟩ := unary_eq e
      rw [ih h]

theorem encode_pos (w : Word) : 0 < encode w := by
  induction w with
  | nil => decide
  | cons b w ih => rw [encode];omega

theorem encode_inj : Function.Injective encode := by
  intro a
  induction a with
  | nil =>
    rintro (_|⟨x,b⟩) h
    · rfl
    · rw [encode,encode] at h;have := encode_pos b;omega
  | cons x a ih =>
    rintro (_|⟨y,b⟩) h
    · rw [encode,encode] at h;have := encode_pos a;omega
    · change 2*encode a+x.toNat = 2*encode b+y.toNat at h
      cases x <;> cases y <;> simp only [Bool.toNat_false,Bool.toNat_true] at h
      all_goals first | omega | exact congrArg (List.cons _) (ih (by omega))

theorem serialize_inj (d : ℕ) : Function.Injective (serialize (d := d)) :=
  fun _ _ h => fields_inj d (chunks_inj (encode_inj h))

end VASS
