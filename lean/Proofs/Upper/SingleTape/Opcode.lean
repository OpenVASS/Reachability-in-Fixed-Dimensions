import Proofs.Transducer.Tapes

/-! Decode a linked instruction into one tape request and a
continuation that reads the returned flag or input bit. -/

namespace VASS.SingleTape

open Printer Function

inductive Request
  | read
  | column (i : ℕ) (m : Move)

def request : Ins → Request
  | .read .. => .read
  | .inc i _ => .column i .right
  | .dec i _ => .column i .left
  | .branch i _ _ decr => .column i (if decr then .left else .stay)
  | _ => .column 0 .stay

def reply : Ins → Option Bool → ℕ × Option Bool
  | .halt, _ => (0, none)
  | .jump n, _ | .inc _ n, _ | .dec _ n, _ => (n, none)
  | .branch _ yes no _, bit => (if bit.getD false then yes else no, none)
  | .read eof _ _, none => (eof, none)
  | .read _ lo hi, some bit => (if bit then hi else lo, none)
  | .emit bit n, _ => (n, some bit)

def Request.result (a : Request) (x : Reg) (u : Word) : Option Bool :=
  match a with
  | .read => u.head?
  | .column i _ => some (flags x i)

def Request.values (a : Request) (x : Reg) : Reg :=
  match a with
  | .read => x
  | .column i m => update x i (adjust (x i) m)

def Request.rest (a : Request) (u : Word) : Word :=
  match a with
  | .read => u.tail
  | .column _ _ => u

theorem request_bound {a : Ins} {r i : ℕ} {m : Move}
    (h : a.count ≤ r) (e : request a = .column i m) : i ≤ r := by
  cases a <;> cases e <;> simp [Ins.count] at h ⊢ <;> omega

theorem request_correct {a : Ins} {x : Reg} {u : Word} {z : Task}
    (h : a.act u.head? (flags x) = some z) :
    reply a ((request a).result x u) = (z.dest, z.emit) ∧
      (request a).values x = (fun j => adjust (x j) (z.motion j)) ∧
      (request a).rest u = (if z.consume then u.tail else u) := by
  cases a with
  | halt => simp [Ins.act] at h
  | jump n =>
    cases h
    simp [request, reply, Request.values, Request.rest, adjust, update_eq_self]
  | inc i n =>
    cases h
    simp [request, reply, Request.values, Request.rest, Steps.adjust_change]
  | dec i n =>
    cases h
    simp [request, reply, Request.values, Request.rest, Steps.adjust_change]
  | branch i yes no decr =>
    by_cases hz : x i = 0
    · have hflag : flags x i = true := by simp [flags, hz]
      simp only [Ins.act, hflag, if_true, Option.some.injEq] at h
      subst z
      cases decr <;>
        simp [request, reply, Request.result, Request.values, Request.rest, adjust,
          hflag, hz]
    · have hflag : flags x i = false := by simp [flags, hz]
      simp only [Ins.act, hflag, Bool.false_eq_true, if_false, Option.some.injEq] at h
      subst z
      simp [request, reply, Request.result, Request.values, Request.rest, hflag, Steps.adjust_change]
  | read eof lo hi =>
    cases u <;> cases h <;>
      simp [request, reply, Request.result, Request.values, Request.rest, adjust]
  | emit bit n =>
    cases h
    simp [request, reply, Request.values, Request.rest, adjust, update_eq_self]

end VASS.SingleTape
