import Proofs.Upper.EvenMachine.Assign
import Proofs.Upper.EvenMachine.Trace

/-! A single body works for every initial hierarchy level. Change
the argument first. If that changes its value then the stack is
being popped, independently of the argument. -/

namespace VASS.Ordinary.EvenMachine

open Printer Bounds

def Body (p : Code) (a : ℕ) :=
  ∀ {b M y i n : ℕ}, i < M → n ≤ y → ∀ w : Stack,
    Pure p (bodyTime a b M y) (i :: n :: b :: w)
      (nextStack b i n :: nextArg b i n :: b :: w)

theorem body_exists : ∃ p a, Body p a := by
  obtain ⟨p,t,ht,hp⟩ := Frame.update_arg
  obtain ⟨q,u,hu,hq⟩ := Frame.update_stack
  obtain ⟨a,ha⟩ := ht.pair hu
  refine ⟨p ;;ₚ q,a+1,?_⟩
  intro b M y i n hi hn w
  let f : Frame := ⟨i,n,b,w⟩
  let g : Frame := ⟨i,nextArg b i n,b,w⟩
  have he : nextStack b i (nextArg b i n) = nextStack b i n := by
    by_cases h : i%b = 0 <;> simp [nextStack,nextArg,h]
  have hv := (hp f).seq (hq g)
  change Pure _ _ _ (nextStack b i (nextArg b i n) :: nextArg b i n :: b :: w) at hv
  rw [he] at hv
  refine hv.more ((F_two_add ?_ ?_).trans (elementary_step a _))
  · exact (ha f).1.trans (elementary_mono _ (by simp only [Frame.size,f]; omega))
  · exact (ha g).2.trans (elementary_mono _ (by
      simp only [Frame.size,g,nextArg]
      split <;> omega))

theorem Trace.realize {p : Code} {a b M Y z x r y t : ℕ}
    (h : Trace b M Y z x r y t) (hp : Body p a) (hr : r = 0) (w : Stack) :
    Pure (.loop p) (t*(1+bodyTime a b M Y)+1)
      (z :: x :: b :: w) (0 :: y :: b :: w) := by
  induction h with
  | refl =>
    rw [hr]
    exact Pure.stop.more (by omega)
  | @step i n r y t hi hn _ ih =>
    apply ((hp hi hn w).again (ih hr)).more
    rw [Nat.succ_mul]
    omega

theorem interpreter :
    ∃ p a, ∀ k x (w : Stack), Pure p (loopTime a k (F k x))
      ((k+1) :: x :: (k+2) :: w) (0 :: F k x :: (k+2) :: w) := by
  obtain ⟨p,a,hp⟩ := body_exists
  refine ⟨.loop p,a,fun k x w => ?_⟩
  have hr := (clock_trace k x).realize hp rfl w
  exact hr.more (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _)

end VASS.Ordinary.EvenMachine
