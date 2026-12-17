import Proofs.Transducer.Table

/-! The counter machine obtained by linking the program. A step
consults one bit of input or one zero flag, at most. -/

namespace VASS.Printer

open Function

abbrev Reg := ℕ → ℕ

structure Task where
  dest : ℕ
  consume : Bool := false
  emit : Option Bool := none
  motion : ℕ → Move := fun _ => .stay

def change (i : ℕ) (m : Move) : ℕ → Move := fun j => if j = i then m else .stay

def Ins.act (b : Option Bool) (z : ℕ → Bool) : Ins → Option Task
  | .halt => none
  | .jump n => some { dest := n }
  | .inc i n => some { dest := n, motion := change i .right }
  | .dec i n => some { dest := n, motion := change i .left }
  | .branch i j k a =>
    if z i then some { dest := j }
    else some { dest := k, motion := change i (if a then .left else .stay) }
  | .read e j k => match b with
    | none => some { dest := e }
    | some v => some { dest := if v then k else j, consume := true }
  | .emit b n => some { dest := n, emit := some b }

def adjust (n : ℕ) : Move → ℕ
  | .left => n-1
  | .stay => n
  | .right => n+1

def flags (x : Reg) : ℕ → Bool := fun i => decide (x i = 0)

inductive Steps (f : Table) : ℕ → ℕ → ℕ → Reg → Reg → Word → Word → Word → Prop
  | one {i x u a} (h : (f i).act (List.head? u) (flags x) = some a) :
      Steps f 1 i a.dest x (fun j => adjust (x j) (a.motion j))
        u (if a.consume then u.tail else u) a.emit.toList
  | seq {t s i j k x y z u v w a b} :
      Steps f t i j x y u v a → Steps f s j k y z v w b →
      Steps f (t+s) i k x z u w (a++b)
  | more {t s i j x y u v a} : Steps f t i j x y u v a → t ≤ s → Steps f s i j x y u v a

namespace Steps

variable {f : Table} {i j k l : ℕ} {x : Reg} {u : Word}

theorem adjust_change (x : Reg) (i : ℕ) (m : Move) :
    (fun j => adjust (x j) (change i m j)) = update x i (adjust (x i) m) := by
  funext j
  by_cases h : j = i
  · subst j; simp only [change,if_true,update_self]
  · rw [change,if_neg h,update_of_ne h,adjust]

theorem jump (h : f j = .jump k) : Steps f 1 j k x x u u [] :=
  .one (a := { dest := k }) (by rw [h];rfl)

theorem inc (h : f j = .inc i k) : Steps f 1 j k x (update x i (x i+1)) u u [] := by
  have he := one (f := f) (i := j) (u := u) (x := x)
    (a := { dest := k, motion := change i .right }) (by rw [h];rfl)
  simpa only [adjust_change] using he

theorem dec (h : f j = .dec i k) : Steps f 1 j k x (update x i (x i-1)) u u [] := by
  have he := one (f := f) (i := j) (u := u) (x := x)
    (a := { dest := k, motion := change i .left }) (by rw [h];rfl)
  simpa only [adjust_change] using he

theorem zero {b : Bool} (h : f j = .branch i k l b) (hz : x i = 0) :
    Steps f 1 j k x x u u [] :=
  .one (a := { dest := k }) (by simp [h,Ins.act,flags,hz])

theorem pos (h : f j = .branch i k l false) (hz : x i ≠ 0) :
    Steps f 1 j l x x u u [] := by
  have he := one (f := f) (i := j) (u := u) (x := x)
    (a := { dest := l, motion := change i .stay }) (by simp [h,Ins.act,flags,hz])
  simp only [adjust_change] at he
  simpa only [adjust,update_eq_self] using he

theorem take (h : f j = .branch i k l true) (hz : x i ≠ 0) :
    Steps f 1 j l x (update x i (x i-1)) u u [] := by
  have he := one (f := f) (i := j) (u := u) (x := x)
    (a := { dest := l, motion := change i .left }) (by simp [h,Ins.act,flags,hz])
  simpa only [adjust_change] using he

theorem emit {b : Bool} (h : f j = .emit b k) : Steps f 1 j k x x u u [b] :=
  .one (a := { dest := k, emit := some b }) (by rw [h];rfl)

theorem done (h : f j = .read i k l) : Steps f 1 j i x x [] [] [] :=
  .one (a := { dest := i }) (by rw [h];rfl)

theorem read {b : Bool} (h : f j = .read i k l) :
    Steps f 1 j (if b then l else k) x x (b::u) u [] :=
  .one (a := { dest := if b then l else k, consume := true }) (by rw [h];rfl)

end Steps

end VASS.Printer
