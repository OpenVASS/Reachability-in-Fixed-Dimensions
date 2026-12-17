import Proofs.Upper.SingleTape.Register
import Proofs.Upper.SingleTape.Lower
import Proofs.Upper.SingleTape.Include
import Proofs.Upper.SingleTape.Reader
import Proofs.Upper.SingleTape.Opcode

/-! A configuration keeps unread input on the right and the register
values on the left. B bounds both the original length and the largest
register value. The tape operations do not receive B as an input. -/

namespace VASS.SingleTape

open Printer

abbrev RegisterState (r : ℕ) := LowerState Phase Bool (2*r+1)
abbrev LocalState (r : ℕ) := Unit ⊕ (ReadState ⊕ RegisterState r)

def device (r : ℕ) : Request → Block (LocalState r) (Option Bool)
  | .read => (reader.left (RegisterState r)).right Unit
  | .column i m => (((lower (access r i m) (2*r+1)).map some).right ReadState).right Unit

structure Stored (r B : ℕ) (v : Reg) (u : Word) (x : Strip) : Prop where
  work : Columns r v x
  data : ∃ j, x.right = input j u ∧ j+2*u.length ≤ 2*B

def rate (r : ℕ) := 40 + 2*(r+1)
def allowance (r B : ℕ) := rate r * (B+2)

theorem read_cost (r B j n : ℕ) (h : j+2*n ≤ 2*B) :
    20*(j+n+2) ≤ allowance r B := by
  apply le_trans _ (Nat.mul_le_mul_right (B+2) (show 40 ≤ rate r from Nat.le_add_right ..))
  omega

theorem register_cost (r B n : ℕ) (h : n ≤ B) :
    columnCost r n ≤ allowance r B := by
  unfold columnCost allowance
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul (Nat.le_add_left ..) (Nat.add_le_add_right h _)

theorem device_step {r B : ℕ} {a : Ins} {v : Reg} {u : Word} {x : Strip}
    (ha : a.count ≤ r) (hv : ∀ i, v i ≤ B) (hx : Stored r B v u x) :
    ∃ y, Executes (device r (request a)) (allowance r B) x ((request a).result v u) y ∧
      Stored r B ((request a).values v) ((request a).rest u) y := by
  obtain ⟨hc,j,hx,hb⟩ := hx
  cases e : request a with
  | read =>
    have hd := read_input x.left (hc.guard 0 (Nat.zero_le _)) j u
    have hd' := (hd.left (RegisterState r)).right Unit
    let j' := j + if u.isEmpty then 0 else 2
    refine ⟨⟨x.left,input j' u.tail⟩,?_,⟨⟨hc.guard,hc.read⟩,j',rfl,?_⟩⟩
    · have he : (⟨x.left,input j u⟩ : Strip) = x := by rw [← hx]
      rw [he] at hd'
      exact Path.more hd' (read_cost r _ _ _ hb)
    · unfold j'
      cases u <;> simp [Request.rest] at hb ⊢ <;> omega
  | column i m =>
    have hi := request_bound ha e
    obtain ⟨y,hy,hw,hr⟩ := access_correct hc hi m
    have hd := (((lower_correct (access_bound hi m) hy).map some).right ReadState).right Unit
    exact ⟨y,Path.more hd (register_cost r _ _ (hv i)),hw,j,hr.trans hx,hb⟩

def prepare : Block Unit (Option Bool) where
  start := ()
  transition _ b := (.inr none,b,false)

theorem prepare_input (r B : ℕ) (w : Word) (hw : w.length ≤ B) :
    ∃ x, Executes (prepare.left (ReadState ⊕ RegisterState r)) 1
        ⟨blank,cells (inputBits w ++ [true])⟩ none x ∧
      Stored r B (fun _ => 0) w x := by
  let u := cells (inputBits w ++ [true])
  have h : Executes prepare 1 ⟨blank,u⟩ none ((Strip.mk blank u).move (u 0) false) :=
    Path.one rfl
  refine ⟨_,h.left _,⟨columns_initial _ _,0,?_,by omega⟩⟩
  change push false (push (u 0) (pop u)) = push false u
  congr 1
  funext i
  cases i <;> rfl

end VASS.SingleTape
