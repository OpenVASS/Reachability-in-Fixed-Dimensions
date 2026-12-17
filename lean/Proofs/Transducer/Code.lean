import Statements.Transducer

/-!
An intermediate counter language. Addresses refer to a list of live
counters. The last three constructs change the static address assignment
without executing a transition. Fresh counters must be released at zero.
-/

namespace VASS.Printer

abbrev Stack := List ℕ

inductive Code
  | stay
  | inc
  | dec
  | emit (b : Bool)
  | seq (p q : Code)
  | loop (p : Code)
  | test (p q : Code)
  | scan (p q : Code)
  | under (p : Code)
  | swap (p : Code)
  | fresh (p : Code)

infixr:55 " ;;ₚ " => Code.seq

/-- Execution in at most the specified number of transitions. A loop
decrements the first counter before each execution of the body. -/
inductive Run : Code → ℕ → Stack → Stack → Word → Word → Word → Prop
  | more {p t s x y u v w} : Run p t x y u v w → t ≤ s → Run p s x y u v w
  | stay {x u} : Run .stay 1 x x u u []
  | inc {a x u} : Run .inc 1 (a::x) ((a+1)::x) u u []
  | dec {a x u} : Run .dec 1 (a::x) ((a-1)::x) u u []
  | emit {b x u} : Run (.emit b) 1 x x u u [b]
  | seq {p q t s x y z u v w a b} :
      Run p t x y u v a → Run q s y z v w b → Run (p ;;ₚ q) (t+s) x z u w (a++b)
  | stop {p x u} : Run (.loop p) 1 (0::x) (0::x) u u []
  | again {p a t s x y z u v w b c} :
      Run p t (a::x) y u v b → Run (.loop p) s y z v w c →
      Run (.loop p) (1+t+s) ((a+1)::x) z u w (b++c)
  | yes {p q t x y u v b} :
      Run p t (0::x) y u v b → Run (.test p q) (1+t) (0::x) y u v b
  | no {p q a t x y u v b} :
      Run q t ((a+1)::x) y u v b → Run (.test p q) (1+t) ((a+1)::x) y u v b
  | done {p q x} : Run (.scan p q) 1 x x [] [] []
  | read {p q b t s x y z u v w a c} :
      Run (if b then q else p) t x y u v a → Run (.scan p q) s y z v w c →
      Run (.scan p q) (1+t+s) x z (b::u) w (a++c)
  | under {p a t x y u v w} :
      Run p t x y u v w → Run (.under p) t (a::x) (a::y) u v w
  | swap {p a b c d t x y u v w} :
      Run p t (b::a::x) (d::c::y) u v w → Run (.swap p) t (a::b::x) (c::d::y) u v w
  | fresh {p t x y u v w} :
      Run p t (0::x) (0::y) u v w → Run (.fresh p) t x y u v w

def Pure (p : Code) (t : ℕ) (x y : Stack) := ∀ u, Run p t x y u u []

namespace Pure

variable {p q : Code} {t s a b c d : ℕ} {x y z : Stack}

theorem more (h : Pure p t x y) (e : t ≤ s) : Pure p s x y := fun u => (h u).more e
theorem stay : Pure .stay 1 x x := fun _ => .stay
theorem inc : Pure .inc 1 (a::x) ((a+1)::x) := fun _ => .inc
theorem dec : Pure .dec 1 (a::x) ((a-1)::x) := fun _ => .dec
theorem seq (h : Pure p t x y) (g : Pure q s y z) :
    Pure (p ;;ₚ q) (t+s) x z := fun u => (h u).seq (g u)
theorem stop : Pure (.loop p) 1 (0::x) (0::x) := fun _ => .stop
theorem again (h : Pure p t (a::x) y) (g : Pure (.loop p) s y z) :
    Pure (.loop p) (1+t+s) ((a+1)::x) z := fun u => .again (h u) (g u)
theorem yes (h : Pure p t (0::x) y) : Pure (.test p q) (1+t) (0::x) y :=
  fun u => .yes (h u)
theorem no (h : Pure q t ((a+1)::x) y) : Pure (.test p q) (1+t) ((a+1)::x) y :=
  fun u => .no (h u)
theorem under (h : Pure p t x y) : Pure (.under p) t (a::x) (a::y) := fun u => .under (h u)
theorem swap (h : Pure p t (b::a::x) (d::c::y)) :
    Pure (.swap p) t (a::b::x) (c::d::y) := fun u => .swap (h u)
theorem fresh (h : Pure p t (0::x) (0::y)) : Pure (.fresh p) t x y := fun u => .fresh (h u)

end Pure

end VASS.Printer
