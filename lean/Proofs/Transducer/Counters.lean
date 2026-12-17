import Proofs.Transducer.Code
import Proofs.Complexity.Work

/-! Arithmetic on the first few live counters. All auxiliary addresses
return to zero. The step bounds include loop tests, even on zero inputs. -/

namespace VASS.Printer

def bypass (p : Code) : Code := .swap (.under p)

theorem Pure.bypass {p t a c b x y} (h : Pure p t (a::x) (c::y)) :
    Pure (bypass p) t (a::b::x) (c::b::y) := h.under.swap

theorem repeat_run {p : Code} {n t : ℕ} (X : ℕ → Stack)
    (h : ∀ i < n, Pure p t (X i) (X (i+1))) :
    Pure (.loop (.under p)) (n*(1+t)+1) (n::X 0) (0::X n) := by
  induction n generalizing X with
  | zero => simpa only [Nat.zero_mul] using (Pure.stop (p := .under p) (x := X 0))
  | succ n ih =>
    have he := ih (fun i => X (i+1)) (fun i hi => h _ (Nat.succ_lt_succ hi))
    exact ((h 0 (Nat.succ_pos _)).under.again he).more (by rw [Nat.succ_mul];omega)

def clear : Code := .loop .stay
def pour : Code := .loop (.under .inc)
def subtract : Code := .loop (.under .dec)
def splitBoth : Code := .loop (.under (.inc ;;ₚ .under .inc))
def plus : Code := .swap (.fresh (.swap splitBoth ;;ₚ pour))

variable (a b c : ℕ) (x : Stack)

theorem clear_run : Pure clear (a*2+1) (a::x) (0::x) := by
  induction a with
  | zero => exact .stop
  | succ a ih => exact (Pure.stay.again ih).more (by omega)

theorem pour_run : Pure pour (a*2+1) (a::b::x) (0::(b+a)::x) := by
  exact repeat_run (n := a) (t := 1) (fun i => (b+i)::x) (fun _ _ => .inc)

theorem sub_run : Pure subtract (a*2+1) (a::b::x) (0::(b-a)::x) := by
  apply repeat_run (n := a) (t := 1) (fun i => (b-i)::x)
  intro i _
  rw [← Nat.sub_sub]
  exact .dec

theorem split_run : Pure splitBoth (a*3+1) (a::b::c::x) (0::(b+a)::(c+a)::x) := by
  exact repeat_run (n := a) (t := 1+1) (fun i => (b+i)::(c+i)::x)
    (fun _ _ => Pure.inc.seq Pure.inc.under)

theorem plus_run : Pure plus (5*b+2) (a::b::x) ((a+b)::b::x) := by
  have h := (split_run b 0 a x).swap
  rw [Nat.zero_add] at h
  have he := pour_run b 0 ((a+b)::x)
  rw [Nat.zero_add] at he
  exact ((h.seq he).fresh.swap).more (by omega)

def literal : ℕ → Code
  | 0 => .stay
  | n+1 => literal n ;;ₚ .inc

theorem literal_run : Pure (literal a) (1+a) (0::x) (a::x) := by
  induction a with
  | zero => exact .stay
  | succ a ih => exact ih.seq .inc

def fetch : ℕ → Code
  | 0 => plus
  | i+1 => bypass (fetch i)

theorem fetch_run (i : ℕ) (h : x[i]? = some a) :
    Pure (fetch i) (5*a+2) (0::x) (a::x) := by
  induction i generalizing x with
  | zero =>
    cases x with
    | nil => simp at h
    | cons b x =>
      simp at h
      subst b
      simpa only [Nat.zero_add] using plus_run 0 a x
  | succ i ih =>
    cases x with
    | nil => simp at h
    | cons b x => exact (ih _ h).bypass

end VASS.Printer
