import Statements.Tape
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation

/-!
A finite description of the three-register simulation. The two sides
of the tape are little-endian binary stacks. Register 2 is scratch.
The pending flag after a push requests a pop of the left stack.
-/

namespace VASS.TapeMachine.Sim

open Function

set_option synthInstance.maxSize 512 in
inductive PC (q : ℕ)
  | enter (p : Fin q)
  | pop (right : Bool) (p : Fin q) (odd : Bool)
  | addOne (right : Bool) (p : Fin q)
  | push (right : Bool) (p : Fin q) (pending bit : Bool)
  | first (right : Bool) (p : Fin q) (pending bit : Bool)
  | second (right : Bool) (p : Fin q) (pending bit : Bool)
  | drain (right : Bool) (p : Fin q) (pending bit : Bool) (popping : Bool)
  | putBack (right : Bool) (p : Fin q) (pending bit : Bool) (popping : Bool)
  | setBit (right : Bool) (p : Fin q) (pending : Bool)
  deriving Fintype

variable {q : ℕ} (M : TapeMachine q)

def index (s : Bool) : Fin 3 := if s then 0 else 1

def regs (s : Bool) (a b c : ℕ) : Fin 3 → ℕ :=
  if s then ![a,b,c] else ![b,a,c]

theorem regs_flip (s : Bool) (a b c : ℕ) : regs s a b c = regs (!s) b a c := by cases s <;> rfl
@[simp] theorem regs_main (s : Bool) (a b c : ℕ) : regs s a b c (index s) = a := by
  cases s <;> rfl
@[simp] theorem regs_work (s : Bool) (a b c : ℕ) : regs s a b c 2 = c := by
  cases s <;> rfl

@[simp] theorem upd_main (s : Bool) (a b c d : ℕ) :
    update (regs s a b c) (index s) d = regs s d b c := by
  funext i
  revert i
  cases s <;> refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) <;> rfl

@[simp] theorem upd_work (s : Bool) (a b c d : ℕ) :
    update (regs s a b c) 2 d = regs s a b d := by
  funext i
  revert i
  cases s <;> refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) <;> rfl

def afterPop (s : Bool) (p : Fin q) (bit : Bool) : PC q :=
  if s then
    let (p',w,right) := M.transition p bit
    if right then .push false p' false w else .push true p' true w
  else .push true p false bit

def afterPush (p : Fin q) (pending : Bool) : PC q :=
  if pending then .pop false p false else .enter p

def afterDrain (s : Bool) (p : Fin q) (pending bit popping : Bool) : PC q :=
  if popping then afterPop M s p bit
  else if bit then .setBit s p pending else afterPush p pending

def code : PC q → Instruction (Fin 3) (PC q)
  | .enter p =>
    match M.halt p with
    | some b => .halt b
    | none => .branch 2 (.pop true p false) (.pop true p false)
  | .pop s p b => .branch (index s) (.drain s p false b true)
      (if b then .addOne s p else .pop s p true)
  | .addOne s p => .inc 2 (.pop s p false)
  | .push s p h b => .branch (index s) (.drain s p h b false) (.first s p h b)
  | .first s p h b => .inc 2 (.second s p h b)
  | .second s p h b => .inc 2 (.push s p h b)
  | .drain s p h b a => .branch 2 (afterDrain M s p h b a) (.putBack s p h b a)
  | .putBack s p h b a => .inc (index s) (.drain s p h b a)
  | .setBit s p h => .inc (index s) (afterPush p h)

abbrev SmallConfig (q : ℕ) := PC q × (Fin 3 → ℕ)

def advance (x : SmallConfig q) : SmallConfig q :=
  match code M x.1 with
  | .inc i p => (p, update x.2 i (x.2 i+1))
  | .branch i p r => if x.2 i = 0 then (p,x.2) else (r,update x.2 i (x.2 i-1))
  | .halt _ => x

def Steps (x y : SmallConfig q) (t : ℕ) := ∃ n ≤ t, (advance M)^[n] x = y

namespace Steps

variable {M} {x y z : SmallConfig q} {t s : ℕ}

theorem refl : Steps M x x 0 := ⟨0,le_rfl,rfl⟩
theorem one (h : advance M x = y) : Steps M x y 1 := ⟨1,le_rfl,h⟩

theorem trans (h : Steps M x y t) (g : Steps M y z s) : Steps M x z (t+s) := by
  obtain ⟨n,hn,rfl⟩ := h
  obtain ⟨m,hm,he⟩ := g
  exact ⟨m+n,by omega,by rw [iterate_add_apply];exact he⟩

theorem more (h : Steps M x y t) (g : t ≤ s) : Steps M x y s := by
  obtain ⟨n,hn,e⟩ := h
  exact ⟨n,hn.trans g,e⟩

end Steps

noncomputable def labels (q : ℕ) := Fintype.equivFin (PC q)

noncomputable def compiled : Machine 3 (Fintype.card (PC q)) where
  input := 0
  start := labels q (.enter M.start)
  code i :=
    match code M ((labels q).symm i) with
    | .inc j p => .inc j (labels q p)
    | .branch j p r => .branch j (labels q p) (labels q r)
    | .halt b => .halt b

noncomputable def number (x : SmallConfig q) : Machine.Config 3 (Fintype.card (PC q)) :=
  (labels q x.1,x.2)

theorem advance_number (x : SmallConfig q) :
    (compiled M).next (number x) = number (advance M x) := by
  simp only [Machine.next,compiled,number,advance,Equiv.symm_apply_apply]
  cases code M x.1 with
  | inc => rfl
  | halt => rfl
  | branch i p r => by_cases h : x.2 i = 0 <;> simp [h]

theorem steps_number {x y : SmallConfig q} {t : ℕ} (h : Steps M x y t) :
    ∃ n ≤ t, ((compiled M).next)^[n] (number x) = number y := by
  obtain ⟨n,hn,rfl⟩ := h
  refine ⟨n,hn,?_⟩
  clear hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,advance_number]

end VASS.TapeMachine.Sim
