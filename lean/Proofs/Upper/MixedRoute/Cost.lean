import Statements.LastInterval
import Proofs.Upper.MixedRoute.Scanned
import Proofs.Upper.OuterCost.Theorem

/-! One elementary estimate for the local stores and the subsequent
component splits. The error in a scan can use the ceiling. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear Linear.Grouping Bounds

variable {d L U n K N : ℕ} {F : Journey d}

theorem local_bound (hf : Used F L) : LocalBound F L :=
  ⟨hf.updates,fun _ hs _ hw => (clamp_length hw.nodup (hw.sub.trans hs)).trans hf.length⟩

theorem Lower.mono (ht : Lower F K) (hle : K ≤ N) : Lower F N := by
  obtain ⟨t,hv,hr,he,hl⟩ := ht
  exact ⟨t,hv.mono hle,hr,he,hl.trans hle⟩

theorem lower_of_part {H : Space d}
    (ht : Outer.OrdinaryPart F.graph F.start F.finish (dimension H) K n)
    (hh : dimension H = 4) (hk : K ≤ N) (hn : n*(2*K+1) ≤ N) : Lower F N := by
  obtain ⟨t,hv,hr,he,hl⟩ := ht
  rw [hh] at he
  exact ⟨t,hv.mono hk,hr,he,hl.trans hn⟩

def Costs (a q b : ℕ) : Prop := ∀ d l L P n U M R E z,
    d ≤ z → l ≤ z+1 → L ≤ z → P ≤ z → n ≤ z → U ≤ z → M ≤ z → R ≤ z →
    E ≤ elementary q z →
    let B := Outer.price d l M R E P
    let Q := Outer.cost d L P (L+n*P) B
    let K := L + elementary a (L+U) + Outer.productCost d l M R E P
    let N := elementary b z
    Q + elementary a (L+U) ≤ N ∧ K ≤ N ∧
      2*(L+1)+2 ≤ N ∧ (2*l+3)*(2*K+1) ≤ N

theorem costs (a q : ℕ) : ∃ b, Costs a q b := by
  obtain ⟨c,hc⟩ := outer_cost.2 a
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := ((((Within.const 9).mul h).add (.const 1)).add (h.elementary q)).elementary c
  refine ⟨b,?_⟩
  intro d l L P n U M R E z hd hl hL hP hn hU hM hR hE B Q K N
  have he : elementary c (Outer.current d l L P n U M R E) ≤ N :=
    (elementary_mono c (show Outer.current d l L P n U M R E ≤ 9*z+1+elementary q z by
      unfold Outer.current; omega)).trans (hb z)
  obtain ⟨_,hu,hk,hf,hs⟩ := hc d l L P n U M R E
  exact ⟨hu.trans he,hk.trans he,hf.trans he,(Nat.le_add_right ..).trans (hs.trans he)⟩

theorem basic_costs {a q b : ℕ}
    (hc : Costs a q b)
    (L U : ℕ) : let K := L + elementary a (L+U)
    K ≤ elementary b (L+U) ∧ 3*(2*K+1) ≤ elementary b (L+U) := by
  obtain ⟨_,hu,_,hs⟩ := hc 0 0 L 0 0 U 0 0 0 (L+U) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _)
  exact ⟨(Nat.le_add_right ..).trans hu,Nat.le_trans
    (Nat.mul_le_mul_left 3 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _)) hs⟩

end VASS.Ordinary.Raw.Terminal.Mixed
