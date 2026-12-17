import Proofs.Upper.SingleTape.Basic
import Proofs.Complexity.Input
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-! Realize one block as a binary tape machine. A block path
allows slack, whereas the tape machine counts individual moves. -/

namespace VASS.SingleTape

open Function

variable {S : Type} {q : ℕ}

private def compile (p : Block S Bool) (code : (S ⊕ Bool) ≃ Fin q) : TapeMachine q where
  start := code (.inl p.start)
  halt state :=
    match code.symm state with
    | .inl _ => none
    | .inr b => some b
  transition state bit :=
    match code.symm state with
    | .inl s =>
      let (t, write, right) := p.transition s bit
      (code t, write, right)
    | .inr _ => (state, bit, true)

private def view (z : TapeMachine.Config q) : Strip :=
  ⟨cells z.2.1, cells z.2.2⟩

private def Represents (code : (S ⊕ Bool) ≃ Fin q) (s : S ⊕ Bool)
    (x : Strip) (z : TapeMachine.Config q) : Prop :=
  z.1 = code s ∧ view z = x

private theorem cells_head (w : Word) : cells w 0 = w.headD false := by
  cases w <;> rfl

private theorem cells_tail (w : Word) : pop (cells w) = cells w.tail := by
  cases w <;> rfl

private theorem one_move (p : Block S Bool) (code : (S ⊕ Bool) ≃ Fin q)
    {s : S} {t : S ⊕ Bool} {x : Strip} {z : TapeMachine.Config q} {b right : Bool}
    (hz : Represents code (.inl s) x z) (h : p.transition s (x.right 0) = (t, b, right)) :
    Represents code t (x.move b right) ((compile p code).next z) := by
  rcases z with ⟨state, l, r⟩
  obtain ⟨rfl, rfl⟩ := hz
  have hstep : p.transition s (r.headD false) = (t, b, right) := by
    simpa only [view, cells_head] using h
  have hnext : (compile p code).next (code (.inl s), l, r) =
      (if right then (code t, b :: l, r.tail)
        else (code t, l.tail, l.headD false :: b :: r.tail)) := by
    simp only [TapeMachine.next, compile, Equiv.symm_apply_apply, hstep]
  rw [hnext]
  cases right <;> simp [Represents, view, Strip.move, cells, cells_head, cells_tail]

private theorem simulate (p : Block S Bool) (code : (S ⊕ Bool) ≃ Fin q)
    {n : ℕ} {s t : S ⊕ Bool} {x y : Strip} (h : Path p n s x t y) :
    ∀ z, Represents code s x z →
      ∃ j ≤ n, Represents code t y ((compile p code).next^[j] z) := by
  induction h with
  | refl =>
    intro z hz
    exact ⟨0, le_rfl, hz⟩
  | one h =>
    intro z hz
    exact ⟨1, le_rfl, by simpa using one_move p code hz h⟩
  | seq _ _ ih₁ ih₂ =>
    intro z hz
    obtain ⟨j, hj, hmiddle⟩ := ih₁ z hz
    obtain ⟨k, hk, hend⟩ := ih₂ _ hmiddle
    refine ⟨k + j, by omega, ?_⟩
    rw [iterate_add_apply]
    exact hend
  | more _ hm ih =>
    intro z hz
    obtain ⟨j, hj, hend⟩ := ih z hz
    exact ⟨j, hj.trans hm, hend⟩

theorem realize {S : Type} [Fintype S] (p : Block S Bool) :
    ∃ (q : ℕ) (M : TapeMachine q), ∀ (w : Word) (b : Bool) (n : ℕ) (y : Strip),
      Executes p n ⟨blank, cells (inputBits w ++ [true])⟩ b y → M.answers w n b := by
  let code := Fintype.equivFin (S ⊕ Bool)
  let M := compile p code
  refine ⟨_, M, fun w b n y h => ?_⟩
  have hstart : Represents code (.inl p.start) ⟨blank, cells (inputBits w ++ [true])⟩
      (M.initial w) := ⟨rfl, rfl⟩
  obtain ⟨j, hj, hend⟩ := simulate p code h _ hstart
  have hanswer : M.answers w j b := by
    unfold TapeMachine.answers
    rw [hend.1]
    simp [M, compile]
  exact hanswer.later hj

end VASS.SingleTape
