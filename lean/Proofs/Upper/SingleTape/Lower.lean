import Proofs.Upper.SingleTape.Jump
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Lower a bounded jump to unit moves. A countdown state holds
the target, the direction and the number of steps after its next move. -/

namespace VASS.SingleTape

abbrev LowerState (S A : Type) (N : ℕ) := S ⊕ ((S ⊕ A) × Bool × Fin N)

variable {S A : Type}

private def original (N : ℕ) : S ⊕ A → LowerState S A N ⊕ A
  | .inl s => .inl (.inl s)
  | .inr a => .inr a

private def descend (N : ℕ) (t : S ⊕ A) (right : Bool) : ℕ → LowerState S A N ⊕ A
  | 0 => original N t
  | n+1 =>
    if hn : n < N then .inl (.inr (t, right, ⟨n, hn⟩)) else original N t

def lower (p : Jump S A) (N : ℕ) : Block (LowerState S A N) A where
  start := .inl p.start
  transition
    | .inl s, bit =>
      let (t, write, right, n) := p.transition s bit
      (descend N t right n, write, right)
    | .inr (t, right, rest), bit => (descend N t right rest.val, bit, right)

private theorem slide_path (p : Jump S A) {N n : ℕ} (t : S ⊕ A) (right : Bool)
    (x : Strip) (hn : n ≤ N) :
    Path (lower p N) n (descend N t right n) x (original N t) (slide x right n) := by
  induction n generalizing x with
  | zero => exact .refl
  | succ n ih =>
    have hlt : n < N := by omega
    have hmove : Path (lower p N) 1 (descend N t right (n+1)) x
        (descend N t right n) (x.move (x.right 0) right) := by
      rw [descend, dif_pos hlt]
      exact .one rfl
    simpa only [Nat.one_add] using hmove.seq (ih _ (Nat.le_of_lt hlt))

private theorem lower_route {p : Jump S A} {N n : ℕ}
    {s t : S ⊕ A} {x y : Strip} (hb : p.Bounded N) (h : Route p n s x t y) :
    Path (lower p N) n (original N s) x (original N t) y := by
  induction h with
  | refl => exact .refl
  | @one s x t b r n h =>
    have hn : n ≤ N := by simpa only [h] using hb s (x.right 0)
    have hmove : Path (lower p N) 1 (original N (.inl s)) x
        (descend N t r n) (x.move b r) := by
      apply Path.one
      simp only [lower, h]
    exact (Nat.add_comm 1 n) ▸ hmove.seq (slide_path p t r _ hn)
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | more _ hm ih => exact ih.more hm

theorem lower_correct {p : Jump S A} {N n : ℕ} {x y : Strip} {a : A}
    (hb : p.Bounded N) (h : Travels p n x a y) : Executes (lower p N) n x a y :=
  lower_route hb h

end VASS.SingleTape
