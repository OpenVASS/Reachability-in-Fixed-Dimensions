import Statements.LogInventory
import Proofs.Upper.LinearMargin.Extra

namespace VASS.Ordinary.Raw.Logarithmic

open Rounding Chain
variable {d k b U R K L N M B m : ℕ} {G T W w u v : List (Arc d)}
    {x y z a c : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {J : Journey d} {A E : End d} {P : Sheet d}

open Linear

abbrev Rows (P : Sheet d) (S : Finset (Fin d)) := Fin P.count ⊕ ↥S

variable {C : Fin P.count → List (Arc d)} {n : Fin P.count → ℕ}
    {X Y : Stocking d}

def times (U : ℕ) (l : Fin d) (j : Fin d) : ℤ := U*one l j

def weights (C : Fin P.count → List (Arc d)) (j : Fin P.count) : ℤ := (C j).length

def rows (P : Sheet d) (S : Finset (Fin d)) (C : Fin P.count → List (Arc d))
    (U : ℕ) : Rows P S → Local.Vars P → ℤ
  | .inl j => one (.inr (.inr j))
  | .inr l => Sum.elim (Sum.elim (times U l.val) 0)
      (Sum.elim (Sum.elim (times U l.val) 0) (-weights C))

def rhs (P : Sheet d) (S : Finset (Fin d)) (k b U R : ℕ) : Rows P S → ℤ
  | .inl _ => (R+1)*rate k b U
  | .inr _ => overhead k b U

theorem read_times (v : Stocking d) :
    Linear.read (times U l) v = (U : ℤ)*v l := by
  rw [← read_one,Linear.read,Linear.read,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

theorem read_weights (v : Fin P.count → ℕ) :
    Linear.read (weights C) v = total C v := by
  simp [Linear.read,weights,total,mul_comm]

theorem read_sides (l : ↥S) (v : Local.Vars P → ℕ) :
    Linear.read (rows P S C U (.inr l)) v =
      ((U*(Local.left v l + Local.right v l) : ℕ) : ℤ) - total C (Local.counts v) := by
  rw [rows,read_pair,read_pair,read_times,read_nil,add_zero,
    read_pair,read_pair,read_times,read_nil,add_zero,read_neg,read_weights,
    ← add_assoc,← mul_add,Int.natCast_mul,Int.natCast_add,sub_eq_add_neg]
  rfl

theorem row_iff (v : Local.Vars P → ℕ)
    (hs : ∀ l, l ∈ S ↔ BothSigns G l ∧ l ≠ i) :
    (∀ j, rhs P S k b U R j ≤ Linear.read (rows P S C U j) v) ↔
    Eligible G (Local.left v) (Local.right v) i C (Local.counts v) k b U R := by
  constructor
  · intro h
    constructor
    · intro j
      have := h (.inl j)
      rw [rhs,rows,read_one] at this
      change (R+1)*rate k b U ≤ v (.inr (.inr j))
      exact_mod_cast this
    · intro l hl hi
      have := h (.inr ⟨l,(hs l).mpr ⟨hl,hi⟩⟩)
      rw [rhs,read_sides] at this
      dsimp only at this
      omega
  · rintro ⟨h₁,h₂⟩ (j|l)
    · rw [rhs,rows,read_one]
      exact_mod_cast (show (R+1)*rate k b U ≤ v (.inr (.inr j)) from h₁ j)
    · obtain ⟨hl,hi⟩ := (hs _).mp l.property
      have := h₂ _ hl hi
      rw [rhs,read_sides]
      omega

end VASS.Ordinary.Raw.Logarithmic
