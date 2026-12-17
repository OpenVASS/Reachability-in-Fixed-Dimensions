import Proofs.Upper.AdvanceRays.Rows
import Proofs.Upper.AdvanceSupport.Scale
import Proofs.Upper.Conic.Theorem

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {M : ℕ} {J H : Type}

namespace Ray

abbrev Form (d : ℕ) (J : Type) := Fin d → J → ℤ

def value [Fintype J] (A : Form d J) (w : J → ℝ) : Stock d := fun i => evaluate (A i) w

def word [Fintype J] (L : List (Form d J)) (w : J → ℝ) :=
  L.map fun A => value A w

variable [Fintype J] {A A' : Form d J} {L : List (Form d J)} {w₀ w' z₀ : J → ℝ}

theorem value_zero (A : Form d J) : value A 0 = 0 := by ext; simp [value,evaluate]

theorem value_add (A : Form d J) (u v : J → ℝ) :
    value A (u+v) = value A u + value A v := funext fun _ => evaluate_add ..

theorem value_scale (A : Form d J) (a : ℝ) (u : J → ℝ) :
    value A (a • u) = a • value A u := funext fun _ => evaluate_smul ..

theorem form_add (A A' : Form d J) (u : J → ℝ) :
    value (A+A') u = value A u + value A' u := by
  ext
  simp [value,evaluate,add_mul,Finset.sum_add_distrib]

theorem sum_word (L : List (Form d J)) (u : J → ℝ) : value L.sum u = (word L u).sum := by
  induction L with
  | nil => ext; simp [word,value,evaluate]
  | cons A L ih =>
    rw [List.sum_cons,form_add,ih]
    exact (List.sum_cons ..).symm

theorem word_scale (L : List (Form d J)) (a : ℝ) (u : J → ℝ) :
    word L (a • u) = scaled a (word L u) := by
  simp [word,scaled,Function.comp_def,value_scale]

def left (H : Type) (A : Form d J) : Form d (J ⊕ H) := fun i => Sum.elim (A i) 0
def right (H : Type) (A : Form d J) : Form d (H ⊕ J) := fun i => Sum.elim 0 (A i)

theorem left_value [Fintype H] (A : Form d J) (u : J ⊕ H → ℝ) :
    value (left H A) u = value A (fun j => u (.inl j)) := by
  ext; simp [value,left,evaluate,Fintype.sum_sum_type]

theorem right_value [Fintype H] (A : Form d J) (u : H ⊕ J → ℝ) :
    value (right H A) u = value A (fun j => u (.inr j)) := by
  ext; simp [value,right,evaluate,Fintype.sum_sum_type]

theorem right_word [Fintype H] (L : List (Form d J)) (u : H ⊕ J → ℝ) :
    word (L.map (right H)) u = word L (fun j => u (.inr j)) := by
  simp [word,Function.comp_def,right_value]

omit [Fintype J] in
theorem left_fits (h : Fits M A) (H : Type) : Fits M (left H A) := by
  rintro i (j|j)
  · exact h _ _
  · simp [left]

omit [Fintype J] in
theorem right_fits (h : Fits M A) (H : Type) : Fits M (right H A) := by
  rintro i (j|j)
  · simp [right]
  · exact h _ _

end Ray
end VASS.Linear.Ledger
