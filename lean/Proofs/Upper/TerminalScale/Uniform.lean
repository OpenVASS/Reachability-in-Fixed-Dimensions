import Proofs.Upper.TerminalScale.Cost

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel

variable {d h l s k K a b c M N P R W S Q T D E m : ℕ}

namespace Resources

open Bounds

structure Params (a b c : ℕ) where
  s : ℕ
  data : Resources
  m : data.M ≤ data.R
  w : data.W = elementary c (s+s+s)
  r : data.R ≤ elementary b (s+data.W+125)
  n : data.N = elementary a data.R
  u : data.S ≤ 2^data.R
  q : data.Q ≤ 2^(data.R+data.R)
  t : data.T ≤ 2*2^(data.R+data.R)

theorem uniform (a b c : ℕ) :
    ∃ k, ∀ p : Params a b c, p.data.total ≤ elementary k p.s := by
  let x : Params a b c → ℕ := fun p => p.s
  let F := elementaryFamily x
  have hx := elementary_start x
  have hw : Within F (fun p => p.data.W) :=
    (((hx.add hx).add hx).elementary c).lower fun p => p.w.le
  have hr : Within F (fun p => p.data.R) :=
    (((hx.add hw).add (.const 125)).elementary b).lower fun p => p.r
  have hm : Within F (fun p => p.data.M) := hr.lower fun p => p.m
  have hn : Within F (fun p => p.data.N) := (hr.elementary a).lower fun p => p.n.le
  have hs : Within F (fun p => p.data.S) := ((Within.const 2).pow hr).lower fun p => p.u
  have hq := (Within.const 2).pow (hr.add hr)
  exact Within.resource_bound (A := Params.data) hm hr hw hs (hq.lower fun p => p.q)
    (((Within.const 2).mul hq).lower fun p => p.t) hn

theorem ranges (h : Scale P R W S Q T) :
    S ≤ 2^R ∧ Q ≤ 2^(R+R) ∧ T ≤ 2*2^(R+R) := by
  have hh : 0 < S := lt_of_lt_of_le (by decide) h.positive
  have he : 2^(R+R/4) ≤ 2^(R+R) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : S ≤ S^(150*(W+1)) := Nat.le_self_pow (by omega) _
  exact ⟨hs.trans h.low,(Nat.le_mul_of_pos_right _ (Nat.pow_pos hh)).trans (h.lower.le.trans he),
    h.ceiling.trans (Nat.mul_le_mul_left _ (h.lower.le.trans he))⟩

end Resources
end VASS.Ordinary.Raw.Terminal
