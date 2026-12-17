import Proofs.Upper.TapeCode.Coding
import Proofs.Upper.TapeCode.Bounds
import Proofs.Upper.Transverse.Implication

namespace VASS.Ordinary.Raw.Reward

open Bounds Chain Layers

namespace Layers.Tape

theorem allowance_cost (u : ℕ) : ∃ a, ∀ L, let K := elementary u L
    2+(K+K)+(rate K+rate K) ≤ elementary a L := by
  have h := (elementary_start (id : ℕ → ℕ)).elementary u
  have hh := h.mul h
  have hr := hh.add hh
  exact ((Within.const 2).add (h.add h)).add (hr.add hr)

theorem stock_cost {n K p q S M E : ℕ}
    (hg : large n K p q + sizeLimit n K p q ≤ M)
    (hp : 0 < M) (hs : S ≤ M+M) (he : 2+(K+K)+(rate K+rate K) ≤ E) :
    large n K p q + S*K < E*M ∧ keep n K p q + rate K*S ≤ E*M := by
  have h₁ := Nat.mul_le_mul_right M he
  rw [add_mul,add_mul,add_mul,add_mul,two_mul] at h₁
  have h₂ := Nat.mul_le_mul_left K hs
  have h₃ := Nat.mul_le_mul_left (rate K) hs
  rw [mul_add] at h₂ h₃
  rw [mul_comm S]
  unfold sizeLimit at hg
  omega

end Layers.Tape

open Layers.Tape

theorem interior_interval : InteriorInterval := by
  obtain ⟨u,hu⟩ := free_tape
  obtain ⟨a,ha⟩ := allowance_cost u
  obtain ⟨c,hc⟩ := size_budget
  let b := u+c+8
  refine ⟨a,b,?_⟩
  intro d J π i j k σ L M B R hL hd hj hr hp _ ho hσ hC hn hij hM hg hs hB hb hR ht hbig
  obtain ⟨C,hC⟩ := hC
  let K := elementary u L
  have h₀ : 0 < B := by omega
  have h₁ : L ≤ K := (Nat.le_add_right ..).trans (elementary_ge ..)
  have h₂ : K ≤ B := (Budget.elementary_index (by unfold b;omega) L).trans hB
  have h₃ : d+8 ≤ B^b := by
    have he := (elementary_ge b L).trans hB
    exact (show d+8 ≤ B by unfold b at he;omega).trans
      (by simpa using Nat.pow_le_pow_right h₀ (show 1 ≤ b by unfold b;omega))
  obtain ⟨p,q,A,hp₁,hp₂,hq₁,hq₂,hl,h⟩ :=
    hu J.graph π i j L J.start J.finish J.word hL hd hj.length hj.updates hr.le hp ho hj.run
  have hm : A.length ≤ cap B K :=
    hl.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ht.le _))
  have hw := (hc B K A.length p q hb h₂ hm hp₂ hq₂).trans
    (Gap.exp_mono (Nat.pow_le_pow_right h₀ (show c ≤ b by unfold b;omega)))
  have hS : J.start.stock i+J.start.stock j ≤ M+M := by unfold room at hM;omega
  obtain ⟨h₄,h₅⟩ := stock_cost (hw.trans ((Gap.exp_mono hR).trans hbig))
    ((Nat.pow_pos (by decide : 0 < 2)).trans_le hbig) hS (ha L)
  exact coding A J.graph π i j k σ p q K J.start J.finish J.word C _ R hij
    hp₁ hp₂ hq₁ hq₂ hσ h hj.run (hC.mono h₁) hn
    ((Int.ofNat_lt.mpr h₄).trans_le hg)
    (fun l hi hj' he => h₅.trans (hs l hi hj' he)) h₃ ((Nat.le_add_left ..).trans hw)

theorem rank_three_ports : Chain.GapPorts 3 := interval_implication interior_interval

end VASS.Ordinary.Raw.Reward
