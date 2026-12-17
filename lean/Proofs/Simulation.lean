import Proofs.Tests

/-! Instructions for the two zero-tested registers. -/

namespace VASS

open Pool

variable {X : Type} {V : (X → ℕ) → Prop} {r : ℕ}

theorem tot_swap (a : Pair) : tot2 a.swap = tot2 a := Nat.add_comm _ _
theorem cap_swap (x : Pool) : (swapP x).cap = x.cap := mass_swap x.2
theorem pack_swap (c z d : ℕ) (a : Pair) :
    swapP (pack c z d a) = pack c z d a.swap := by
  simp [pack,swapP,swapQ,qD,qV,qY,qW,tot_swap]
  rfl

theorem Sim.turn {T : X → Cost} (h : Sim V r T) :
    Sim V r (fun x a b n => T x a.swap b.swap n) := by
  obtain ⟨p,hp,h⟩ := h
  refine ⟨_,swapP_write hp, fun x => ⟨?_,?_⟩⟩
  · intro s t e
    obtain ⟨n,hc,hz,hd,he⟩ := (h x).sound e
    rw [cap_swap,cap_swap] at hc
    rw [cap_swap] at hd he
    exact ⟨n,hc,hz,hd,he⟩
  · intro a b n e
    obtain ⟨m,ha,hb,hm⟩ := (h x).full e
    rw [tot_swap] at ha hb
    refine ⟨m,ha,hb,fun c z d hc => ?_⟩
    rw [pack_swap,pack_swap]
    exact hm _ _ _ hc

abbrev pushL (n : ℕ) : Action Pair := put n ⊗ₐ keep
abbrev popL (n : ℕ) : Action Pair := take n ⊗ₐ keep
abbrev pushR (n : ℕ) : Action Pair := keep ⊗ₐ put n
abbrev popR (n : ℕ) : Action Pair := keep ⊗ₐ take n

theorem sim_pushL {n : X → ℕ} (h : Arithmetic V n) :
    Sim V r (fun x => Cost.pure (pushL (n x))) := by
  refine ⟨_,idle.tensor (idle.tensor ((take_write h).tensor ((put_write h).tensor idle))),
    fun x => ⟨?_,?_⟩⟩
  · rintro ⟨z,d,c,a,b⟩ ⟨z',d',c',a',b'⟩ ⟨hz,hd,hc,ha,hb⟩
    dsimp [take,put,keep] at hz hd hc ha hb
    exact ⟨0,by unfold cap; dsimp [free,tot2,regs];omega,hz,le_of_eq hd,fun _ => ⟨⟨ha,hb⟩,rfl⟩⟩
  · rintro ⟨a,b⟩ ⟨u,v⟩ _ ⟨⟨ha,hb⟩,rfl⟩
    change u = a + n x at ha
    change b = v at hb
    refine ⟨u+v,by simp only [tot2];omega,le_rfl,fun c z d hc => ⟨rfl,rfl,?_,ha,hb⟩⟩
    simp only [take,pack,tot2]
    omega

theorem sim_popL {n : X → ℕ} (h : Arithmetic V n) :
    Sim V r (fun x => Cost.pure (popL (n x))) := by
  refine ⟨_,idle.tensor (idle.tensor ((put_write h).tensor ((take_write h).tensor idle))),
    fun x => ⟨?_,?_⟩⟩
  · rintro ⟨z,d,c,a,b⟩ ⟨z',d',c',a',b'⟩ ⟨hz,hd,hc,ha,hb⟩
    dsimp [take,put,keep] at hz hd hc ha hb
    exact ⟨0,by unfold cap; dsimp [free,tot2,regs];omega,hz,le_of_eq hd,fun _ => ⟨⟨ha,hb⟩,rfl⟩⟩
  · rintro ⟨a,b⟩ ⟨u,v⟩ _ ⟨⟨ha,hb⟩,rfl⟩
    change a = u + n x at ha
    change b = v at hb
    refine ⟨a+b,le_rfl,by simp only [tot2];omega,fun c z d hc => ⟨rfl,rfl,?_,ha,hb⟩⟩
    simp only [put,pack,tot2]
    omega

theorem sim_pushR {n : X → ℕ} (h : Arithmetic V n) :
    Sim V r (fun x => Cost.pure (pushR (n x))) :=
  (sim_pushL h).turn.congr fun _ _ _ _ => and_congr and_comm Iff.rfl

theorem sim_popR {n : X → ℕ} (h : Arithmetic V n) :
    Sim V r (fun x => Cost.pure (popR (n x))) :=
  (sim_popL h).turn.congr fun _ _ _ _ => and_congr and_comm Iff.rfl

def zeroL : Cost := fun a b n => a.1 = 0 ∧ a = b ∧ n = 1
def zeroR : Cost := fun a b n => a.2 = 0 ∧ a = b ∧ n = 1

theorem sim_zeroL (hr : 0 < r) : Sim V r (fun _ => zeroL) := by
  refine ⟨_,take_one.tensor ((J_write 0).copies (.const r)),fun _ => ⟨?_,?_⟩⟩
  · rintro x y ⟨hz,h⟩
    obtain ⟨hm,hd,he⟩ := tests_sound h
    refine ⟨1,hm,hz,hd,fun e => ?_⟩
    obtain ⟨hv,hxy⟩ := he e
    exact ⟨hv hr,congrArg Prod.snd hxy,rfl⟩
  · rintro a _ _ ⟨ha,rfl,rfl⟩
    refine ⟨_,le_rfl,le_rfl,fun c z d hc => ⟨rfl,?_⟩⟩
    have H := tests_full r d (c-tot2 a,a) ha
    rw [show mass (d,c-tot2 a,a) = c from Nat.sub_add_cancel hc] at H
    exact H

theorem sim_zeroR (hr : 0 < r) : Sim V r (fun _ => zeroR) := by
  apply (sim_zeroL hr).turn.congr
  intro x a b n
  exact and_congr Iff.rfl (and_congr (Prod.swap_inj) Iff.rfl)

theorem Sim.pure_seq {p q : X → Action Pair}
    (h : Sim V r (fun x => Cost.pure (p x))) (h' : Sim V r (fun x => Cost.pure (q x))) :
    Sim V r (fun x => Cost.pure ((p x).seq (q x))) := by
  apply (h.seq h').congr
  intro x a b n
  constructor
  · rintro ⟨u,i,j,⟨e,rfl⟩,⟨f,rfl⟩,rfl⟩
    exact ⟨⟨u,e,f⟩,rfl⟩
  · rintro ⟨⟨u,e,f⟩,rfl⟩
    exact ⟨u,0,0,⟨e,rfl⟩,⟨f,rfl⟩,rfl⟩

/-- Move a multiple of p from the left register, depositing q per group. -/
def pump (p q : ℕ) : Action Pair := (take p ⊗ₐ put q).star

theorem sim_pump (p q : ℕ) : Sim V r (fun _ => Cost.pure (pump p q)) := by
  apply Sim.pure_star
  apply ((sim_popL (.const p)).pure_seq (sim_pushR (.const q))).congr
  rintro x ⟨a,b⟩ ⟨c,d⟩ n
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨⟨u,v⟩,⟨ha,hb⟩,hc,hd⟩
    change b = v at hb
    change u = c at hc
    subst u; subst v
    exact ⟨ha,hd⟩
  · rintro ⟨h,h'⟩
    exact ⟨(c,b),⟨h,rfl⟩,rfl,h'⟩

theorem pump_iff (p q : ℕ) (a b : Pair) :
    pump p q a b ↔ ∃ n, a.1 = b.1 + p*n ∧ b.2 = a.2 + q*n := by
  simp only [pump,Action.star_iff,tensor_rep,take_rep,put_rep,Action.tensor,take,put]

end VASS
