import Proofs.Upper.SingleTape.Device
import Proofs.Upper.SingleTape.Dispatch
import Proofs.Upper.SingleTape.Budget

/-! A network with one entry block and two copies of every linked
instruction. The extra Boolean remembers the last output bit. On a
run emitting exactly one bit, that bit is the final answer. -/

namespace VASS.SingleTape

open Printer

abbrev Control (m : ℕ) := Option (Fin m × Bool)

def location (m i : ℕ) (b : Bool) : Control m ⊕ Bool :=
  if h : i < m then .inl (some (⟨i,h⟩,b)) else .inr b

def network (f : Table) (m r : ℕ) : Network (Control m) (LocalState r) (Option Bool) where
  start := none
  work
    | none => prepare.left _
    | some (i,_) => device r (request (f i.val))
  next
    | none, _ => location m 0 false
    | some (i,b), a =>
      let z := reply (f i.val) a
      location m z.1 (z.2.getD b)

def lastBit (b : Bool) : Word → Bool
  | [] => b
  | c :: w => lastBit c w

theorem lastBit_append (b : Bool) (a c : Word) :
    lastBit b (a ++ c) = lastBit (lastBit b a) c := by
  induction a generalizing b with
  | nil => rfl
  | cons bit a ih => exact ih bit

theorem lastBit_option (b : Bool) (a : Option Bool) :
    lastBit b a.toList = a.getD b := by cases a <;> rfl

variable {f : Table} {m r B i j t : ℕ} {v v' : Reg} {u u' out : Word}

theorem network_one {z : Task} (hf : Fits f m r)
    (he : (f i).act u.head? (flags v) = some z)
    (b : Bool) {x : Strip} (hx : Stored r B v u x) (hv : ∀ l, v l ≤ B) :
    ∃ y, Path (network f m r).compile (allowance r B)
        ((network f m r).loc (location m i b)) x
        ((network f m r).loc (location m z.dest (lastBit b z.emit.toList))) y ∧
      Stored r B (fun l => adjust (v l) (z.motion l)) (if z.consume then u.tail else u) y := by
  have hi : i < m := by
    by_contra hn
    rw [hf.terminal _ (Nat.le_of_not_lt hn)] at he
    contradiction
  obtain ⟨y,hy,hs⟩ := device_step (hf.bounded _ hi) hv hx
  obtain ⟨heq,hval,hrest⟩ := request_correct he
  rw [hval,hrest] at hs
  refine ⟨y,?_,hs⟩
  have g := (network f m r).step (some (⟨i,hi⟩,b)) hy
  let a := reply (f i) ((request (f i)).result v u)
  change Path _ _ _ _ ((network f m r).loc (location m a.1 (a.2.getD b))) _ at g
  have ea : a = (z.dest,z.emit) := heq
  rw [ea] at g
  rw [lastBit_option,show location m i b = .inl (some (⟨i,hi⟩,b)) by simp [location,hi]]
  exact g

theorem network_steps (hf : Fits f m r) (h : Steps f t i j v v' u u' out)
    (b : Bool) {x : Strip} (hx : Stored r B v u x) (hv : ∀ l, v l + t ≤ B) :
    ∃ y, Path (network f m r).compile (t * allowance r B)
        ((network f m r).loc (location m i b)) x
        ((network f m r).loc (location m j (lastBit b out))) y ∧ Stored r B v' u' y := by
  induction h generalizing b x with
  | one he =>
    rw [Nat.one_mul]
    exact network_one hf he b hx (fun l => (Nat.le_succ _).trans (hv l))
  | @seq t s i j k v w z u u' u'' a c ha _ ih ig =>
    obtain ⟨y,hy,hs⟩ := ih b hx (fun l => by have := hv l; omega)
    have hw : ∀ l, w l + s ≤ B := by
      intro l
      have h₁ := (steps_growth ha).1 l
      have h₂ := hv l
      omega
    obtain ⟨q,hq,hz⟩ := ig (lastBit b a) hs hw
    rw [Nat.add_mul,lastBit_append]
    exact ⟨q,hy.seq hq,hz⟩
  | more _ e ih =>
    obtain ⟨y,hy,hs⟩ := ih b hx (fun l => (Nat.add_le_add_left e _).trans (hv l))
    exact ⟨y,hy.more (Nat.mul_le_mul_right _ e),hs⟩

end VASS.SingleTape
