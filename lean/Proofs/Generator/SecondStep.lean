import Proofs.Generator.SecondRound
import Proofs.Generator.Conversion

/-! A completed round removes one readable argument token and adds
one to h. The fixed extra increment of h is placed at the end. -/

namespace VASS.Gen.Second

open Action

def tick : Action Triple := put 1 ⊗ₐ keep ⊗ₐ take 1
def cycles (ρ : ℚ) (l : Digits) := (step (round ρ) tick l).star
def last : Action Triple := put 1 ⊗ₐ keep ⊗ₐ keep
def finishUp (ρ : ℚ) := step (fun _ => convertEnd ρ) last

def op (N : ℕ) (l : Digits) :=
  start l ;;ₐ cycles (rho N) l ;;ₐ finishUp (rho N) l

theorem op_code (N : ℕ) : LCode (op N) :=
  start_code.seq ((LCode.step (round_code (rho N))
    (fun {_ _} => put_one.tensor (idle.tensor pooled_take))).star.seq
    (LCode.step (convert_code (rho N)).stage
      (fun {_ _} => put_one.tensor (idle.tensor Writes.skip))))

variable {l : Digits} {N x : ℕ} {w : Coeff}

theorem cycles_safe (hγ : w.γ = plusGap x l) {u v : State} (e : cycles w.ρ (x::l) u v)
    (hw : w.OK (argument u.1)) (ha : u.2.OK)
    (hs : 0 ≤ (w.prices (rate (x::l)) (argument u.1) (argument u.1)).slack u.2) :
    u.1.1 + argument u.1 = v.1.1 + argument v.1 ∧ w.OK (argument v.1) ∧ v.2.OK ∧
      0 ≤ (w.prices (rate (x::l)) (argument v.1) (argument v.1)).slack v.2 := by
  induction e with
  | refl => exact ⟨rfl,hw,ha,hs⟩
  | @tail c d _ h ih =>
    obtain ⟨⟨he,h₁,h₂⟩,h⟩ := h
    change d.1.1 = c.1.1+1 at he
    change c.1.2.1 = d.1.2.1 at h₁
    change c.1.2.2 = d.1.2.2+1 at h₂
    have hc : argument c.1 = argument d.1 + 1 := by unfold argument;omega
    have hr : c.1.2.2 ≤ argument d.1 + 1 := by unfold argument;omega
    obtain ⟨hh,hz,ok,hc'⟩ := ih
    rw [hc] at hh hz hc'
    obtain ⟨hd,_,h'⟩ := (round_safe hγ hz hr).run h ok
    exact ⟨by omega,hz.down (Nat.le_succ _),hd,hc'.trans h'⟩

theorem op_sound (hlen : l.length ≤ N) {u v : Triple} {a b : Bank}
    (e : op N (x::l) (u,a) (v,b)) (ha : Valid ((x+1)::l) u.1 (argument u) a) :
    Valid (x::l) v.1 (argument v) b := by
  obtain ⟨⟨s,c⟩,e₁,⟨t,d⟩,e₂,⟨hh,h₁,h₂⟩,e₃⟩ := e
  obtain ⟨hu,hu',hc⟩ := start_sound (l := (x+1)::l) (u := u) (v := s) (a := a) (b := c) e₁ ha
  change v.1 = t.1+1 at hh
  have ht : argument v = argument t := congrArg₂ Nat.add (Eq.symm h₁) (Eq.symm h₂)
  rw [hu,hu'] at hc
  have hw := weights_ok hlen (le_refl (argument s)) s.1 x
  have he := enter hlen s.1 (argument s) x hc.1
  obtain ⟨hj,hz,hd,hs'⟩ := cycles_safe (w := weights N s.1 (argument s) x l) (x := x) (l := l) rfl e₂ hw hc.1 (hc.2.trans he)
  obtain ⟨hb,_,he'⟩ := (convert_safe (w := weights N s.1 (argument s) x l) (l := l) (x := x) rfl hz).run e₃ hd
  have eq : v.1 + argument v = s.1 + argument s + 1 := by dsimp at hj;omega
  have hle := exit_le eq N x l
  exact ⟨hb,(hs'.trans he').trans (Prices.mono hle hle hle hb)⟩

theorem cycles_full (hγ : w.γ = plusGap x l) (hu : w.c ≤ rate (x::l)) (h r : ℕ)
    (hw : w.OK r) {a : Bank} (ha : Balanced (w.prices (rate (x::l)) r r) a)
    (hm : 0 < a.m) (ht : a.t = 0) :
    ∃ b : Bank, Realize (cycles w.ρ (x::l)) ((h,0,r),a) ((h+r,0,0),b) ∧
      Balanced (w.prices (rate (x::l)) 0 0) b ∧ 0 < b.m ∧ b.t = 0 := by
  induction r generalizing h a with
  | zero => exact ⟨_,Realize.refl _ _,ha,hm,ht⟩
  | succ n ih =>
    obtain ⟨b,e,hb,hb₁,hb₂⟩ := round_full hγ hw hu ha hm ht
    obtain ⟨c,g,hc⟩ := ih (h+1) (hw.down (Nat.le_succ _)) hb hb₁ hb₂
    rw [show h+(n+1) = h+1+n by omega]
    have hstep : tick (h,0,n+1) (h+1,0,n) := ⟨rfl,rfl,rfl⟩
    exact ⟨_,Realize.head (Realize.step hstep e) g,hc⟩

theorem op_full (hlen : l.length ≤ N) {z : ℕ} {a : Bank}
    (ha : Tight ((x+1)::l) 0 z a) :
    ∃ b : Bank, Realize (op N (x::l)) ((0,z,0),a) ((z+1,0,0),b) ∧
      Tight (x::l) (z+1) 0 b ∧ Parked b := by
  obtain ⟨e,he⟩ := start_full ha
  have hw := weights_ok hlen (le_refl z) 0 x
  have hu := c_le_rate N 0 z x l
  have hb : Balanced ((weights N 0 z x l).prices (rate (x::l)) z z) (ready a) := by
    apply he.1.change
    rw [entry_exact N]
    simp [Prices.due,Prices.flat,Coeff.prices,ready,Bank.t,Bank.park]
  obtain ⟨b,g,hb,hm,ht⟩ := cycles_full rfl hu 0 z hw hb ha.2 rfl
  rw [Nat.zero_add] at g
  obtain ⟨c,u,hc,hc'⟩ := convert_full rfl rfl hlen (hw.down (Nat.zero_le _)) hu hb hm
  have hstep : last (z,0,0) (z+1,0,0) := ⟨rfl,rfl,rfl⟩
  refine ⟨c,Realize.seq (P := start (x::l)) e (g.seq (Realize.step hstep u)),
    ⟨?_,Parked.pos hc'⟩,hc'⟩
  simpa only [Nat.zero_add] using (show Balanced (.flat (price (x::l) (0+z+1) 0)) c by
    rw [exit_exact N];exact hc)

end VASS.Gen.Second
