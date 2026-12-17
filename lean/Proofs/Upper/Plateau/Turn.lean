import Statements.Plateau
import Proofs.Upper.PartialAdvance.Theorem

/-! Reverse a stock plan by reversing the word and negating every
generator. The old and new cuts have exactly the same readings. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Shelf

variable {G : ℕ} {ms : List X}


def turn (p : List (Stock d)) := p.reverse.map (fun v => -v)
def opposite (C : I → Stock d → Prop) := fun i v => C i (-v)

@[simp] theorem turn_turn (p : List (Stock d)) : turn (turn p) = p := by
  simp [turn,List.map_reverse]

@[simp] theorem opposite_opposite (C : I → Stock d → Prop) : opposite (opposite C) = C := by
  funext i v
  simp [opposite]

theorem turn_append (p q : List (Stock d)) : turn (p++q) = turn q ++ turn p := by
  simp [turn]

theorem total (p : List (Stock d)) : (turn p).sum = -p.sum := by
  induction p with
  | nil => simp [turn]
  | cons v p ih =>
    rw [show v::p = [v]++p from rfl,turn_append,List.sum_append,ih]
    simp [turn,add_comm]

theorem cost (p : List (Stock d)) : expense (turn p) = expense p := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    have he : variation (-v) = variation v := by ext; simp [variation]
    have hg : expense (turn [v]) = variation v := by simp [turn,expense,he]
    rw [show v::p = [v]++p from rfl,turn_append,expense_append,ih,hg,add_comm]
    exact (expense_cons v p).symm

theorem cuts (hu : u <+: p) (x : Stock d) :
    ∃ w, w <+: turn p ∧ ∀ i, (x+p.sum) i + w.sum i = x i + u.sum i := by
  obtain ⟨v,rfl⟩ := hu
  rw [turn_append]
  refine ⟨turn v,List.prefix_append ..,?_⟩
  intro i
  rw [total,List.sum_append,Pi.add_apply,Pi.add_apply,Pi.neg_apply]
  ring

theorem paid (h : Paid T x p) : Paid T (x+p.sum) (turn p) := by
  intro u hu i hi
  obtain ⟨w,hw,he⟩ := cuts hu (x+p.sum)
  rw [turn_turn] at hw
  rw [total,add_neg_cancel_right] at he
  rw [← he i]
  exact h w hw i hi

theorem conic {a : I} (h : Conic (C a) v) : Conic (opposite C a) (-v) := by
  obtain ⟨J,hJ,g,b,hg,hb,rfl⟩ := h
  refine ⟨J,hJ,fun i => -g i,b,fun i => ?_,hb,?_⟩
  · simpa [opposite] using hg i
  simp [Finset.sum_neg_distrib]

theorem assigned (h : Assigned f C cs p) : Assigned f (opposite C) cs.reverse (turn p) := by
  induction h with
  | nil => exact .nil
  | @cons a v cs p hv _ ih =>
    rw [List.reverse_cons,show v::p = [v]++p from rfl,turn_append]
    exact ih.append (.cons (conic hv) .nil)

theorem small (h : SmallColumns C M) : SmallColumns (opposite C) M := by
  intro i v hv
  obtain ⟨a,ha,he⟩ := h i (-v) hv
  refine ⟨-a,fun j => ?_,?_⟩
  · simpa using ha j
  have hf : liftRow (-a) = -liftRow a := by ext; simp [liftRow]
  rw [hf,he,neg_neg]

theorem snoc (h : Greedy.Complete f S k cs) (g : Greedy.Full f S ds) :
    Greedy.Complete f S (k+1) (cs++ds) := by
  induction h with
  | nil => simpa using Greedy.Complete.cons g .nil
  | cons h _ ih =>
    rw [List.append_assoc]
    exact .cons h ih

theorem complete (h : Greedy.Complete f S k cs) :
    Greedy.Complete f S k cs.reverse := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.reverse_append]
    apply snoc ih
    intro i hi
    obtain ⟨x,hx,he⟩ := h i hi
    exact ⟨x,List.mem_reverse.mpr hx,he⟩

end Shelf
end VASS.Linear.Ledger
