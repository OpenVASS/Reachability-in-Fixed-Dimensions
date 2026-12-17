import Proofs.Transducer.Counters

namespace VASS.Printer

open Numerical

def times : Code := .fresh (.swap (.loop (.under plus)) ;;ₚ pour)
def raiseTo : Code := .fresh (.inc ;;ₚ .swap (.loop (.under times)) ;;ₚ pour)
def replaceArg : Code := .under clear ;;ₚ pour

def timesCost (a b : ℕ) := a*(1+(5*b+2))+1+(a*b*2+1)
def powerCost (a b : ℕ) := 1+(b*(1+timesCost (a^b+1) a)+1+(a^b*2+1))
def replaceCost (a b : ℕ) := (b*2+1)+(a*2+1)

variable (a b : ℕ) (x : Stack)

theorem times_run : Pure times (timesCost a b) (a::b::x) ((a*b)::b::x) := by
  have h := repeat_run (p := plus) (n := a) (t := 5*b+2) (fun i => i*b::b::x)
    (by intro i _;simp only [Nat.succ_mul i b]; exact plus_run _ _ _)
  simp only [Nat.zero_mul] at h
  have e := pour_run (a*b) 0 (b::x)
  rw [Nat.zero_add] at e
  exact (h.swap.seq e).fresh

theorem pow_intermediate {i : ℕ} (hi : i < b) : a^i ≤ a^b+1 := by
  cases a with
  | zero =>
    cases i with
    | zero => rw [pow_zero];exact Nat.succ_pos _
    | succ i => rw [pow_succ,Nat.mul_zero];exact Nat.zero_le _
  | succ a => exact Nat.le_succ_of_le (Nat.pow_le_pow_right (by omega) hi.le)

theorem times_mono {a c : ℕ} (h : a ≤ c) : timesCost a b ≤ timesCost c b := by
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _)

theorem power_run : Pure raiseTo (powerCost a b) (b::a::x) ((a^b)::a::x) := by
  have h := repeat_run (p := times) (n := b) (t := timesCost (a^b+1) a)
    (fun i => a^i::a::x) (by
      intro i hi
      simp only [pow_succ]
      exact (times_run _ _ _).more (times_mono _ (pow_intermediate _ _ hi)))
  simp only [pow_zero] at h
  have e := pour_run (a^b) 0 (a::x)
  rw [Nat.zero_add] at e
  exact (Pure.inc.seq (h.swap.seq e)).fresh

theorem replace_run : Pure replaceArg (replaceCost a b) (a::b::x) (0::a::x) := by
  have e := pour_run a 0 x
  rw [Nat.zero_add] at e
  exact (clear_run b x).under.seq e

def binary : Op → Code
  | .add => pour
  | .sub => subtract
  | .mul => times ;;ₚ replaceArg
  | .pow => raiseTo ;;ₚ replaceArg

def cost : Op → ℕ → ℕ → ℕ
  | .add, _, b | .sub, _, b => b*2+1
  | .mul, a, b => timesCost b a + replaceCost (b*a) a
  | .pow, a, b => powerCost a b + replaceCost (a^b) a

theorem binary_run (o : Op) :
    Pure (binary o) (cost o a b) (b::a::x) (0::o.apply a b::x) := by
  cases o with
  | add => exact pour_run _ _ _
  | sub => exact sub_run _ _ _
  | mul =>
    change Pure _ _ _ (0::(a*b)::x)
    rw [Nat.mul_comm a b]
    exact (times_run b a x).seq (replace_run _ _ _)
  | pow => exact (power_run a b x).seq (replace_run _ _ _)

open Bounds

variable {Y : Type} {S : Family Y} {f g : Y → ℕ}

theorem times_small (h : Within S f) (e : Within S g) :
    Within S (fun y => timesCost (f y) (g y)) :=
  ((h.mul ((Within.const 1).add (((Within.const 5).mul e).add (.const 2)))).add (.const 1)).add
    (((h.mul e).mul (.const 2)).add (.const 1))

theorem replace_small (h : Within S f) (e : Within S g) :
    Within S (fun y => replaceCost (f y) (g y)) :=
  ((e.mul (.const 2)).add (.const 1)).add ((h.mul (.const 2)).add (.const 1))

theorem power_small (h : Within S f) (e : Within S g) :
    Within S (fun y => powerCost (f y) (g y)) :=
  (Within.const 1).add (((e.mul ((Within.const 1).add
    (times_small ((h.pow e).add (.const 1)) h))).add (.const 1)).add
      (((h.pow e).mul (.const 2)).add (.const 1)))

theorem cost_small (o : Op) (h : Within S f) (e : Within S g) :
    Within S (fun y => cost o (f y) (g y)) := by
  cases o with
  | add | sub => exact (e.mul (.const 2)).add (.const 1)
  | mul => exact (times_small e h).add (replace_small (e.mul h) h)
  | pow => exact (power_small h e).add (replace_small (h.pow e) h)

end VASS.Printer
