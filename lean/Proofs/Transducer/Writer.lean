import Proofs.Transducer.Counters

namespace VASS.Printer

/-- After subtracting the marker test token, the final group of one
or two tokens determines the low bit. -/
def halfBody : Code := .under .inc ;;ₚ
  .test (.emit false) (.dec ;;ₚ .test (.emit true) .stay)
def halve : Code := .loop halfBody
def writeBody : Code := .fresh (.swap halve ;;ₚ pour)
def writer : Code := .loop writeBody

theorem last_pair (b : Bool) (a : ℕ) (x : Stack) :
    Run halve 7 ((1+b.toNat)::a::x) (0::(a+1)::x) [] [] [b] := by
  cases b with
  | false =>
    have h : Run halfBody (1+(1+1)) (0::a::x) (0::(a+1)::x) [] [] [false] :=
      Run.inc.under.seq Run.emit.yes
    exact (h.again Run.stop).more (by decide)
  | true =>
    have h : Run halfBody (1+(1+(1+(1+1)))) (1::a::x) (0::(a+1)::x) [] [] [true] :=
      Run.inc.under.seq (Run.dec.seq Run.emit.yes).no
    exact h.again Run.stop

theorem drop_pair (n a : ℕ) (x : Stack) :
    Run halfBody 5 ((n+2)::a::x) ((n+1)::(a+1)::x) [] [] [] :=
  Run.inc.under.seq ((Run.dec (a := n+2)).seq (Run.no (a := n) Run.stay)).no

theorem pairs_run (k : ℕ) (b : Bool) (a : ℕ) (x : Stack) :
    Run halve (6*(k+1)+1) ((2*k+1+b.toNat)::a::x) (0::(a+(k+1))::x) [] [] [b] := by
  induction k generalizing a with
  | zero => exact last_pair b a x
  | succ k ih =>
    have h := ih (a+1)
    rw [show a+1+(k+1) = a+(k+1+1) by omega,
      show 2*k+1+b.toNat = (2*k+b.toNat)+1 by omega] at h
    rw [show 2*(k+1)+1+b.toNat = (2*k+b.toNat)+2+1 by omega]
    exact ((drop_pair _ _ _).again h).more (by omega)

theorem write_bit (n : ℕ) (b : Bool) (x : Stack) (hn : 0 < n) :
    Run writeBody (8*n+2) ((2*n+b.toNat-1)::x) (n::x) [] [] [b] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := pairs_run k b 0 x
  rw [Nat.zero_add] at h
  have e := pour_run (k+1) 0 x
  rw [Nat.zero_add] at e
  rw [show 2*(k+1)+b.toNat-1 = 2*k+1+b.toNat by omega]
  exact (h.swap.seq (e [])).fresh.more (by omega)

theorem length_lt_encode (w : Word) : w.length < encode w := by
  induction w with
  | nil => decide
  | cons b w ih => rw [List.length_cons,encode];omega

theorem writer_run_aux (w : Word) (x : Stack) (B : ℕ) (h : encode w ≤ B) :
    Run writer (w.length*(8*B+3)+4) (encode w::x) (0::x) [] [] w := by
  induction w with
  | nil =>
    have hz : Run writeBody 2 (0::x) (0::x) [] [] [] :=
      (Run.stop.swap.seq Run.stop).fresh
    simpa only [List.length_nil,Nat.zero_mul,Nat.zero_add,encode] using hz.again Run.stop
  | cons b w ih =>
    have hp := length_lt_encode w
    rw [encode] at h
    have hn : encode w ≤ B := by omega
    have e := (write_bit (encode w) b x (by omega)).again (ih hn)
    rw [show 2*encode w+b.toNat-1+1 = 2*encode w+b.toNat by omega] at e
    rw [List.length_cons,encode]
    exact e.more (by rw [Nat.succ_mul w.length];omega)

def writeCost (n : ℕ) := n*(8*n+3)+4

theorem writer_run (w : Word) (x : Stack) :
    Run writer (writeCost (encode w)) (encode w::x) (0::x) [] [] w :=
  (writer_run_aux w x _ le_rfl).more
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (length_lt_encode w).le) _)

open Bounds

theorem write_small {Y : Type} {S : Family Y} {n : Y → ℕ} (h : Within S n) :
    Within S (fun y => writeCost (n y)) :=
  (h.mul (((Within.const 8).mul h).add (.const 3))).add (.const 4)

end VASS.Printer
