import Proofs.Upper.ReachLoop.Walk
import Proofs.Upper.SelectAxis.Along

namespace VASS.Ordinary.Raw.Reward

open Bounds Access

theorem reach_loop : ReachLoop := by
  obtain ⟨a,ha⟩ := Reversible.schedule
  have h := elementary_start (id : ℕ → ℕ)
  have hk := h.elementary a
  have hr := hk.add hk
  have hb := (hk.add ((h.add (hk.mul hr)).add (hk.mul hk))).add (.const 1)
  have hu := hb.end_factor.add hk
  have hv := (((hb.add hu).add (.const 1)).add (hr.add (.const 1))).add
    ((Within.const 8).mul (hu.mul hk))
  obtain ⟨c,hc⟩ := hv.add ((hb.mark_factor.add (.const 1)).mul hk)
  refine ⟨c,?_⟩
  intro d J L D p w hd hj hw hne hl B
  let K := elementary a (L+D)
  let b := K + (L+D+K*(K+K)+K*K) + 1
  have h₀ : L ≤ K := (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (elementary_ge ..))
  have h₁ : K ≤ b := by unfold b;omega
  have hj' := hj.mono (Nat.le_add_right L D)
  have h₂ : Access.price K b ≤ B := hc (L+D)
  rcases ha J (L+D) (by omega) hj'.length hj'.updates hj'.strong hj'.run hj'.paid b h₁ with
    hh|⟨s,_⟩
  · exact .inl (hh.mono ((Nat.le_add_left ..).trans h₂))
  · exact .inr (Access.walk s hj.paid (Nat.succ_pos _) hw hne (hl.trans h₀)
      (show D+K*(K+K)+K*K ≤ b by unfold b;omega) h₂)

end VASS.Ordinary.Raw.Reward
