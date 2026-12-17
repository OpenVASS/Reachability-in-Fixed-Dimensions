import Proofs.Transducer.Counters

namespace VASS.Printer

open Numerical

def double : Code := .fresh (plus ;;ₚ pour)

def accumulate (b : Bool) : Code :=
  (if b then .swap plus else .stay) ;;ₚ double ;;ₚ .under (.under .inc)

def scanWord : Code := .scan (accumulate false) (accumulate true)
def reader : Code := .inc ;;ₚ scanWord ;;ₚ pour

theorem double_run (p : ℕ) (x : Stack) :
    Pure double (7*p+3) (p::x) ((p+p)::x) := by
  have h := plus_run 0 p x
  simp only [Nat.zero_add] at h
  exact ((h.seq (pour_run p p x)).fresh).more (by omega)

theorem accumulate_run (b : Bool) (p q n : ℕ) (x : Stack) :
    Pure (accumulate b) (12*p+6) (p::q::n::x)
      ((p+p)::(q+b.toNat*p)::(n+1)::x) := by
  have h : Pure (if b then .swap plus else .stay) (5*p+2)
      (p::q::n::x) (p::(q+b.toNat*p)::n::x) := by
    cases b
    · simp only [Bool.toNat_false,Nat.zero_mul,Nat.add_zero]
      exact Pure.stay.more (by omega)
    · simp only [Bool.toNat_true,Nat.one_mul]
      exact (plus_run q p _).swap
  exact (h.seq ((double_run _ _).seq Pure.inc.under.under)).more (by omega)

/-- The unread suffix will contribute its binary value, including its
final marker, multiplied by the current place value. -/
theorem scan_run (w : Word) (p q n B : ℕ) (x : Stack) (hp : p*2^w.length ≤ B) :
    ∃ a c, a ≤ B ∧ c+a = q+p*encode w ∧
      Run scanWord (w.length*(12*B+7)+1) (p::q::n::x) (a::c::(n+w.length)::x) w [] [] := by
  induction w generalizing p q n with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,pow_zero,Nat.mul_one,encode] at hp ⊢
    exact ⟨p,q,hp,rfl,.done⟩
  | cons b w ih =>
    rw [List.length_cons,pow_succ,mul_comm _ 2,← mul_assoc,mul_two] at hp
    obtain ⟨a,c,ha,hc,he⟩ := ih (p+p) (q+b.toNat*p) (n+1) hp
    refine ⟨a,c,ha,?_,?_⟩
    · rw [hc,encode,Nat.mul_add,← Nat.mul_assoc p 2,mul_two,Nat.mul_comm p b.toNat]
      omega
    · have hu : Run (if b then accumulate true else accumulate false) (12*p+6)
          (p::q::n::x) ((p+p)::(q+b.toNat*p)::(n+1)::x) w w [] := by
        cases b <;> exact accumulate_run _ _ _ _ _ _
      have hd := Run.read hu he
      rw [List.length_cons,show n+(w.length+1) = n+1+w.length by omega]
      have hpb : p ≤ B := (Nat.le_add_right p p).trans
        ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans hp)
      exact hd.more (by rw [Nat.succ_mul w.length];omega)

def readCost (n : ℕ) := 1 + (n*(12*2^n+7)+1 + (2^n*2+1))

theorem reader_run (w : Word) (x : Stack) :
    Run reader (readCost w.length) (0::0::0::x) (0::encode w::w.length::x) w [] [] := by
  obtain ⟨a,c,ha,hc,he⟩ := scan_run w 1 0 0 (2^w.length) x (by simp)
  simp only [Nat.one_mul,Nat.zero_add] at hc he
  have hp := pour_run a c (w.length::x)
  rw [hc] at hp
  exact Run.inc.seq (he.seq (hp.more (show a*2+1 ≤ 2^w.length*2+1 by omega) []))

open Bounds

theorem read_small {Y : Type} {S : Family Y} {n : Y → ℕ} (h : Within S n) :
    Within S (fun y => readCost (n y)) :=
  let e := (Within.const 2).pow h
  (Within.const 1).add (((h.mul (((Within.const 12).mul e).add (.const 7))).add (.const 1)).add
    ((e.mul (.const 2)).add (.const 1)))

end VASS.Printer
