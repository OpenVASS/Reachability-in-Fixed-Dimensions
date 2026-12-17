import Proofs.Upper.SingleTape.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-! The input block returns to its starting cell. On a successful read it
moves two cells from the length and data fields into the leading ones. -/

namespace VASS.SingleTape

inductive ReadState where
  | prefix
  | inspect
  | emptyGap
  | markGap
  | skipPrefix
  | delimiter
  | takeBit
  | rewindZeros (bit : Bool)
  | rewindOnes (result : Option Bool)
  deriving Fintype

def reader : Block ReadState (Option Bool) where
  start := .prefix
  transition
    | .prefix, true => (.inl .prefix, true, true)
    | .prefix, false => (.inl .inspect, false, true)
    | .inspect, true => (.inl .emptyGap, true, false)
    | .inspect, false => (.inl .markGap, true, false)
    | .emptyGap, b => (.inl (.rewindOnes none), b, false)
    | .markGap, _ => (.inl .skipPrefix, true, true)
    | .skipPrefix, b => (.inl .delimiter, b, true)
    | .delimiter, false => (.inl .delimiter, false, true)
    | .delimiter, true => (.inl .takeBit, false, true)
    | .takeBit, b => (.inl (.rewindZeros b), true, false)
    | .rewindZeros b, false => (.inl (.rewindZeros b), false, false)
    | .rewindZeros b, true => (.inl (.rewindOnes (some b)), true, false)
    | .rewindOnes a, true => (.inl (.rewindOnes a), true, false)
    | .rewindOnes a, false => (.inr a, false, true)

private def pile (b : Bool) : ℕ → Side → Side
  | 0, s => s
  | n + 1, s => push b (pile b n s)

private theorem pile_push (b : Bool) (n : ℕ) (s : Side) :
    pile b n (push b s) = pile b (n + 1) s := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (push b) ih

private theorem push_pop (s : Side) : push (s 0) (pop s) = s := by
  funext i
  cases i <;> rfl

/-- Move the viewpoint from the first cell of the right side to the
nearest cell of the left side, without changing the tape. -/
private def front (l r : Side) : Strip := ⟨pop l, push (l 0) r⟩

private theorem step_right {q : ReadState} {t : ReadState ⊕ Option Bool} {a b : Bool}
    (h : reader.transition q a = (t, b, true)) (l r : Side) :
    Path reader 1 (.inl q) ⟨l, push a r⟩ t ⟨push b l, r⟩ :=
  .one (p := reader) (s := q) (x := ⟨l, push a r⟩) (t := t) (b := b) (r := true) h

private theorem step_left {q : ReadState} {t : ReadState ⊕ Option Bool} {a b : Bool}
    (h : reader.transition q a = (t, b, false)) (l r : Side) :
    Path reader 1 (.inl q) (front (push a l) r) t (front l (push b r)) :=
  .one (p := reader) (s := q) (x := front (push a l) r) (t := t) (b := b) (r := false) h

private theorem scan_right (q : ReadState) (b : Bool)
    (h : reader.transition q b = (.inl q, b, true)) (n : ℕ) (l r : Side) :
    Path reader n (.inl q) ⟨l, pile b n r⟩ (.inl q) ⟨pile b n l, r⟩ := by
  induction n generalizing l with
  | zero => exact .refl
  | succ n ih =>
    have path := (step_right h l (pile b n r)).seq (ih (push b l))
    rw [pile_push] at path
    simpa only [Nat.add_comm 1 n] using path

private theorem scan_left (q : ReadState) (b : Bool)
    (h : reader.transition q b = (.inl q, b, false)) (n : ℕ) (l r : Side) :
    Path reader n (.inl q) (front (pile b n l) r) (.inl q) (front l (pile b n r)) := by
  induction n generalizing r with
  | zero => exact .refl
  | succ n ih =>
    have path := (step_left h (pile b n l) r).seq (ih (push b r))
    rw [pile_push] at path
    simpa only [Nat.add_comm 1 n] using path

private theorem rewind (a : Option Bool) (l : Side) (h : l 0 = false) (j : ℕ) (t : Side) :
    Path reader (j + 1) (.inl (.rewindOnes a)) (front (pile true j l) t)
      (.inr a) ⟨l, pile true j t⟩ := by
  apply (scan_left (.rewindOnes a) true rfl j l t).seq
  have hl : push false (pop l) = l := by rw [← h, push_pop]
  simpa only [front, h, hl] using
    (step_right (q := .rewindOnes a) (t := .inr a) (a := false) (b := false)
      rfl (pop l) (pile true j t))

private theorem cells_replicate (b : Bool) (n : ℕ) (w : Word) :
    cells (List.replicate n b ++ w) = pile b n (cells w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, cells, pile, ih]

private theorem input_layout (j : ℕ) (w : Word) :
    input j w = pile true j
      (push false (pile false w.length (push true (cells (w ++ [true]))))) := by
  simp only [input, inputBits, List.append_assoc, List.cons_append, List.nil_append,
    cells_replicate, cells]

private theorem read_nil (l : Side) (h : l 0 = false) (j : ℕ) :
    Executes reader (20 * (j + 0 + 2)) ⟨l, input j []⟩ none ⟨l, input j []⟩ := by
  let t := push true blank
  let z := push false (push true t)
  let L := pile true j l
  have p₀ := scan_right .prefix true rfl j l z
  have p₁ := step_right (q := .prefix) (t := .inl .inspect)
    (a := false) (b := false) rfl L (push true t)
  have p₂ := step_left (q := .inspect) (t := .inl .emptyGap)
    (a := true) (b := true) rfl (push false L) t
  have p₃ := step_left (q := .emptyGap) (t := .inl (.rewindOnes none))
    (a := false) (b := false) rfl L (push true t)
  have p₄ := rewind none l h j z
  have path := p₀.seq (p₁.seq (p₂.seq (p₃.seq p₄)))
  have path := path.more (show j + (1 + (1 + (1 + (j + 1)))) ≤ 20 * (j + 0 + 2) by omega)
  simpa only [Executes, input_layout] using path

private theorem read_cons (l : Side) (h : l 0 = false) (j : ℕ) (b : Bool) (w : Word) :
    Executes reader (20 * (j + (b :: w).length + 2)) ⟨l, input j (b :: w)⟩
      (some b) ⟨l, input (j + 2) w⟩ := by
  let n := w.length
  let t := cells (w ++ [true])
  let z := push true (push b t)
  let r := pile false n z
  let L := pile true j l
  let L₁ := pile true (j + 2) l
  have p₀ := scan_right .prefix true rfl j l (push false (push false r))
  have p₁ := step_right (q := .prefix) (t := .inl .inspect)
    (a := false) (b := false) rfl L (push false r)
  have p₂ := step_left (q := .inspect) (t := .inl .markGap)
    (a := false) (b := true) rfl (push false L) r
  have p₃ := step_right (q := .markGap) (t := .inl .skipPrefix)
    (a := false) (b := true) rfl L (push true r)
  have p₄ := step_right (q := .skipPrefix) (t := .inl .delimiter)
    (a := true) (b := true) rfl (push true L) r
  have p₅ := scan_right .delimiter false rfl n L₁ z
  have p₆ := step_right (q := .delimiter) (t := .inl .takeBit)
    (a := true) (b := false) rfl (pile false n L₁) (push b t)
  have p₇ := step_left (q := .takeBit) (t := .inl (.rewindZeros b))
    (a := b) (b := true) rfl (push false (pile false n L₁)) t
  have p₈ := scan_left (.rewindZeros b) false rfl (n + 1) L₁ (push true t)
  let r₁ := pile false (n + 1) (push true t)
  have p₉ := step_left (q := .rewindZeros b) (t := .inl (.rewindOnes (some b)))
    (a := true) (b := true) rfl (pile true (j + 1) l) r₁
  have p₁₀ := rewind (some b) l h (j + 1) (push true r₁)
  have path := p₀.seq (p₁.seq (p₂.seq (p₃.seq (p₄.seq
    (p₅.seq (p₆.seq (p₇.seq (p₈.seq (p₉.seq p₁₀)))))))))
  rw [pile_push] at path
  have path := path.more (m := 20 * (j + (b :: w).length + 2)) (by
    simp only [n, List.length_cons]
    omega)
  simpa only [Executes, input_layout, List.length_cons, List.cons_append, cells] using path

theorem read_input (l : Side) (h : l 0 = false) (j : ℕ) (w : Word) :
    Executes reader (20 * (j + w.length + 2)) ⟨l, input j w⟩ w.head?
      ⟨l, input (j + if w.isEmpty then 0 else 2) w.tail⟩ := by
  cases w with
  | nil => simpa using read_nil l h j
  | cons b w => simpa using read_cons l h j b w

end VASS.SingleTape
