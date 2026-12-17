import Proofs.Upper.Stretch.Quotient

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear
open scoped Classical
noncomputable section

variable {d M R N D E : ℕ} {x y : Stocking d} {s t : Chain d} {A B : Model d}

namespace Stretch

abbrev Ends (d : ℕ) := Bool × Fin d

def atEnd (A : Model d) (j : Ends d) := if j.1 then A.right j.2 else A.left j.2

def rate (D E : ℕ) (j : Ends d) := if j.1 then E else D

def augment (A : Model d) (D E : ℕ) : A.R ⊕ Ends d → A.X ⊕ Ends d → ℤ
  | .inl i => Sum.elim (A.row i) 0
  | .inr j => Sum.elim (one (atEnd A j)) (fun k => -(rate D E j : ℤ)*one j k)

def aux (A : Model d) (M D E : ℕ) (j : Ends d) :=
  count M (rate D E j) (A.old (atEnd A j))

def pad (A : Model d) (M D E : ℕ) : Model d where
  X := A.X ⊕ Ends d
  R := A.R ⊕ Ends d
  finX := inferInstance
  finR := inferInstance
  row := augment A D E
  old := Sum.elim A.old (aux A M D E)
  left i := .inl (A.left i)
  right i := .inl (A.right i)

theorem inner (v : A.X ⊕ Ends d → ℕ) (i : A.R) :
    read (augment A D E (.inl i)) v = read (A.row i) (v ∘ Sum.inl) := by
  rw [augment,read_pair,read_nil,add_zero]

theorem outer (v : A.X ⊕ Ends d → ℕ) (j : Ends d) :
    read (augment A D E (.inr j)) v =
      (v (.inl (atEnd A j)) : ℤ) - (rate D E j : ℤ)*v (.inr j) := by
  rw [augment,read_pair,read_one]
  simp [Linear.read,one,ite_mul,sub_eq_add_neg]

theorem old_end (j : Ends d) :
    read (augment A D E (.inr j)) (Sum.elim A.old (aux A M D E)) =
      rest M (rate D E j) (A.old (atEnd A j)) := by
  rw [outer]
  exact identify ..

theorem fits (h : Bare s M R N A) (hd : Period M R D s.first) (he : Period M R E s.last) :
    Fits (2^M) (augment A D E) := by
  rintro (i|j) (a|k)
  · exact h.coeff i a
  · exact Nat.zero_le _
  · exact one_fits (atEnd A j) a (Nat.pow_pos (by decide))
  · simp only [augment,Sum.elim_inr,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    apply (Nat.mul_le_mul_left _ (one_fits j k Nat.zero_lt_one)).trans
    rw [mul_one,rate]
    split
    · exact he.1
    · exact hd.1

theorem small (h : Bare s M R N A) (hd : Period M R D s.first) (he : Period M R E s.last) :
    SmallReadings (2^(R+(2*M+2))) (pad A M D E).row (pad A M D E).old := by
  change SmallReadings _ (augment A D E) (Sum.elim A.old (aux A M D E))
  rintro (i|⟨b,i⟩)
  · rw [inner]
    exact (h.rhs _).trans budget
  · rw [old_end,Int.natAbs_natCast]
    cases b
    · rw [← h.first] at hd
      exact rest_size hd i
    · rw [← h.last] at he
      exact rest_size he i

end Stretch
end
end VASS.Ordinary.Raw.Terminal
