import Proofs.Upper.SelectAxis.Motion

namespace VASS.Ordinary.Raw

open Linear.Ordered
variable {d L M N B D E R F T : ℕ} {J : Journey d}
    {G w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Axis d} {C : Chart d} {a b s t : ℤ}

open Bounds

theorem select_axis : SelectAxis := by
  obtain ⟨a,ha⟩ := axis_rule
  have h := elementary_start (id : ℕ → ℕ)
  have h₁ := h.elementary a
  have h₂ := h₁.mul (h₁.mul h₁)
  obtain ⟨c,hc⟩ := h₁.pair (h₂.add h₂)
  have h₃ : Within (elementaryFamily id) Chart.multiplier :=
    (Chart.allowance.add (h.mul (h.add h))).add h
  obtain ⟨m,hm⟩ := h₃
  obtain ⟨b,hb⟩ := ((Within.const 4).mul ((h.elementary c).elementary m)).add (.const 1)
  refine ⟨b,c,?_⟩
  intro d J π i L F hd hj hg hp hs hF hr hf hi
  have h₄ : 4*Chart.multiplier (elementary c L) < F :=
    le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ (hm _))) (le_trans (hb L) hF)
  have hl := (Nat.le_add_right L c).trans (elementary_ge c L)
  obtain ⟨A,hA⟩ := ha _ _ _ _ hd hj.length hj.updates hg hp hs hi.1
  obtain ⟨k,hk⟩ := max_motion hj.run i
  have he := Selection.excludes hd hj hp hs hl h₄ hr hf hi hk
  exact he.choose hA (hc L).1 (hc L).2 (hi.motion hj.run).le hk

end VASS.Ordinary.Raw
