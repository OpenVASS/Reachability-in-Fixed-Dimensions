import Statements.FixedDirection
import Proofs.Upper.Scripts.Price

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}
variable {s t o e : List (Event d)} {f : Check d → List (Arc d)}
variable {S I : Finset (Fin d)} {i : Fin d} {H Q N T R W X : ℕ} {b y : Row d}


/-- There is just one kind of additional cut, after a debit. -/
theorem cut (h : encode k s = u ++ v) :
    (∃ o e n, s = o ++ e ∧ u = encode k o ∧ v = encode n e) ∨
    (∃ o e n j, s = o ++ .stop j::e ∧ u = encode k o ++ [debit n j] ∧
      v = refund n j :: encode (n+1) e) := by
  induction s generalizing k u with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact Or.inl ⟨[],[],k,rfl,rfl,rfl⟩
  | cons a s ih =>
    cases u with
    | nil => exact Or.inl ⟨[],a::s,k,rfl,rfl,h.symm⟩
    | cons b u =>
      cases a with
      | edge a =>
        rw [encode,List.cons_append] at h
        obtain ⟨rfl,ht⟩ := List.cons.inj h
        rcases ih ht with ⟨o,e,n,rfl,rfl,rfl⟩ | ⟨o,e,n,j,rfl,rfl,rfl⟩
        · exact Or.inl ⟨.edge a::o,e,n,rfl,rfl,rfl⟩
        · exact Or.inr ⟨.edge a::o,e,n,j,rfl,rfl,rfl⟩
      | stop j =>
        rw [encode,List.cons_append] at h
        obtain ⟨rfl,ht⟩ := List.cons.inj h
        cases u with
        | nil => exact Or.inr ⟨[],s,k,j,rfl,rfl,ht.symm⟩
        | cons b u =>
          obtain ⟨rfl,ht'⟩ := List.cons.inj ht
          rcases ih ht' with ⟨o,e,n,rfl,rfl,rfl⟩ | ⟨o,e,n,c,rfl,rfl,rfl⟩
          · exact Or.inl ⟨.stop j::o,e,n,rfl,rfl,rfl⟩
          · exact Or.inr ⟨.stop j::o,e,n,c,rfl,rfl,rfl⟩

theorem raw_cut (h : bare s = u ++ v) :
    ∃ o e, s = o ++ e ∧ bare o = u ∧ bare e = v := by
  induction s generalizing u with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨[],[],rfl,rfl,rfl⟩
  | cons a s ih =>
    cases a with
    | stop j =>
      obtain ⟨o,e,rfl,rfl,rfl⟩ := ih h
      exact ⟨.stop j::o,e,rfl,rfl,rfl⟩
    | edge a =>
      cases u with
      | nil => exact ⟨[],.edge a::s,rfl,rfl,h⟩
      | cons b u =>
        obtain ⟨rfl,ht⟩ := List.cons.inj h
        obtain ⟨o,e,rfl,rfl,rfl⟩ := ih ht
        exact ⟨.edge a::o,e,rfl,rfl,rfl⟩

theorem reaches_iff : Reaches x (encode k s) i H ↔ Reaches x (bare s) i H := by
  constructor
  · rintro ⟨u,v,h,he⟩
    rcases cut h with ⟨o,e,n,rfl,rfl,rfl⟩|⟨o,e,n,j,rfl,rfl,rfl⟩
    · rw [encode_effect] at he
      exact ⟨_,_,bare_append ..,he⟩
    · rw [effect_append,encode_effect,effect_cons,effect_nil] at he
      simp only [debit,Pi.neg_apply,Check.bill] at he
      exact ⟨_,_,bare_append ..,by omega⟩
  · rintro ⟨u,v,h,he⟩
    obtain ⟨o,e,rfl,rfl,rfl⟩ := raw_cut h
    exact ⟨_,_,encode_append k o e,by rw [encode_effect];exact he⟩

theorem prior_of_before (h : Before x (encode k s) i H) : Prior x s i H := by
  rintro a e b rfl
  rw [encode_append] at h
  rw [← encode_effect k]
  cases e <;> rw [encode] at h <;> exact h _ _ _ rfl

theorem bare_before (h : Before x (encode k s) i H) : Before x (bare s) i H := by
  intro u a v e
  obtain ⟨o,t,rfl,rfl,he⟩ := raw_cut e
  cases t with
  | nil => contradiction
  | cons => exact prior_of_before h _ _ _ rfl

end VASS.Ordinary.Travel.Layer
