import Proofs.Generator.Argument
import Proofs.Generator.ExpRound
import Proofs.Generator.Core

/-! The complete h operation. The decrement may be placed at the end,
since no code in the rounds touches h. -/

namespace VASS.Gen.Exp

open Action

def tick : Action Triple := keep ⊗ₐ backward
def cycles (l : Digits) := (step round tick l).star
def closeOut := step (fun _ => endTrees) (take 1 ⊗ₐ raw)
def op (l : Digits) := start l ;;ₐ cycles l ;;ₐ closeOut l

theorem op_code : LCode op :=
  start_code.seq ((LCode.step round_code
    (fun {_ _} => idle.tensor (put_one.tensor pooled_take))).star.seq
    (LCode.step end_code.stage (fun {_ _} => take_one.tensor raw_write)))

variable {l : Digits} {R v : ℚ}

theorem cycles_safe (hl : l ≠ []) (hr : R = rate l - v) (hv : 0 ≤ v) (hg : v ≤ gap l)
    {x y : State} (e : cycles l x y) (ha : x.2.OK)
    (hs : 0 ≤ (prices R v x.1.2.2 x.1.2.2).slack x.2) :
    x.1.1 = y.1.1 ∧ argument x.1 = argument y.1 ∧ y.2.OK ∧
      0 ≤ (prices R v y.1.2.2 y.1.2.2).slack y.2 := by
  induction e with
  | refl => exact ⟨rfl,rfl,ha,hs⟩
  | @tail c d _ h ih =>
    obtain ⟨⟨he,h₁,h₂⟩,h⟩ := h
    change d.1.2.1 = c.1.2.1 + 1 at h₁
    change c.1.2.2 = d.1.2.2 + 1 at h₂
    obtain ⟨hh,hz,hc,hs⟩ := ih
    rw [h₂] at h hs
    obtain ⟨hd,_,h'⟩ := (round_safe hl hr hv hg _).run h hc
    exact ⟨hh.trans he,by unfold argument at *;omega,hd,hs.trans h'⟩

theorem op_sound (hl : l ≠ []) {u v : Triple} {a b : Bank} (e : op l (u,a) (v,b))
    (ha : Valid l u.1 (argument u) a) : Valid l v.1 (argument v) b := by
  obtain ⟨⟨s,c⟩,e₁,⟨t,d⟩,e₂,⟨hh,hz⟩,e₃⟩ := e
  obtain ⟨hu,hu',hc⟩ := start_sound e₁ ha
  change t.1 = v.1 + 1 at hh
  have ht : s.1 = t.1 := by
    exact Action.invariant (p := step round tick l) (P := fun x => s.1 = x.1.1)
        (fun _ _ g h => h.trans g.1.1) e₂ rfl
  rw [hu,ht,hh,hu'] at hc
  have hr := exit_price l v.1 (argument s)
  obtain ⟨hv,hg⟩ := discount_bounds hl v.1 (argument s)
  have he := enter_le hl v.1 (argument s) (Nat.le_add_left _ _) c hc.1
  obtain ⟨_,hs,hd,hs'⟩ := cycles_safe hl hr hv hg e₂ hc.1 (hc.2.trans he)
  have h₀ := mul_le_mul_of_nonneg_left (f_mono (Nat.zero_le t.2.2)) hv
  have he₀ := Prices.mono (P := prices _ _ t.2.2 t.2.2)
    (Q := prices (price l v.1 (G (argument s))) (discount l v.1 (argument s)) 0 0)
    (add_le_add_right h₀ _) (add_le_add_right h₀ _) le_rfl hd
  obtain ⟨hb,_,he'⟩ := (end_safe hl hr hv).run e₃ hd
  have hle : argument v ≤ G (argument s) := by
    rw [hs];exact raw_le hz
  have hle' := exit_le hl v.1 (argument s) hle
  exact ⟨hb,((hs'.trans he₀).trans he').trans (Prices.mono hle' hle' hle' hb)⟩

theorem cycles_full (hl : l ≠ []) (hr : R = rate l - v) (hr' : 0 ≤ R) (hv : 0 ≤ v)
    (h i r : ℕ) {a : Bank} (ha : Balanced (prices R v r r) a) (hm : 0 < a.m) (ht : a.t = 0) :
    ∃ b : Bank, Realize (cycles l) ((h,i,r),a) ((h,i+r,0),b) ∧
      Balanced (prices R v 0 0) b ∧ 0 < b.m ∧ b.t = 0 := by
  induction r generalizing i a with
  | zero => exact ⟨_,Realize.refl _ _,ha,hm,ht⟩
  | succ n ih =>
    obtain ⟨b,e,hb,hb₁,hb₂⟩ := round_full hl hr hr' hv n ha hm ht
    obtain ⟨c,g,hc⟩ := ih (i+1) hb hb₁ hb₂
    rw [show i+(n+1) = i+1+n by omega]
    have hstep : tick (h,i,n+1) (h,i+1,n) := ⟨rfl,rfl,rfl⟩
    exact ⟨_,Realize.head (Realize.step hstep e) g,hc⟩

theorem op_full (hl : l ≠ []) {h z : ℕ} {a : Bank} (ha : Tight l (h+1) z a) :
    ∃ b : Bank, Realize (op l) ((h+1,z,0),a) ((h,G z,0),b) ∧
      Tight l h (G z) b ∧ Parked b := by
  obtain ⟨e,he⟩ := start_full ha
  have hr := exit_price l h z
  have hr' := (price_pos hl h (G z)).le
  have hv := (discount_bounds hl h z).1
  have hb : Balanced (prices (price l h (G z)) (discount l h z) z z) (ready a) := by
    apply he.1.change
    rw [enter_price]
    simp [Prices.due,Prices.flat,prices,ready,Bank.park]
  obtain ⟨b,g,hb,hm,ht⟩ := cycles_full hl hr hr' hv (h+1) 0 z hb ha.2 rfl
  rw [Nat.zero_add] at g
  obtain ⟨c,u,hc,hc'⟩ := end_full hl hr hr' hv hb hm ht
  have hstep : (take 1 ⊗ₐ raw) (h+1,z,0) (h,G z,0) := ⟨rfl,raw_exact z⟩
  exact ⟨c,e.seq (g.seq (Realize.step hstep u)),⟨hc,Parked.pos hc'⟩,hc'⟩

end VASS.Gen.Exp
