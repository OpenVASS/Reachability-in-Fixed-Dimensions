import Statements.ShortCase
import Proofs.Upper.SelectAxis.Basic

namespace VASS.Ordinary.Raw.Reward.Closed

open Rounding Chain
variable {d m L M N B D E F K H T X R U V p q r b : ℕ} {J : Journey d}
    {G W w u v f : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {σ : ℤ} {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y z a : Config d}

theorem wide (hS : Sector J π i j k σ F K) (hw : Run J.graph J.start J.word J.finish)
    (h : π.total J.start J.finish ≤ (effect J.word i).natAbs)
    (hl : BothSigns J.graph l) (hne : l ≠ j) :
    width J π i ≤ 2*(J.start.stock l + J.finish.stock l) := by
  by_cases he : l = i
  · subst l
    have := hw.effect_eq i
    unfold width
    omega
  have hf : distance J ≤ F*max (J.start.stock l) (J.finish.stock l) := by
    by_contra! h'
    exact ((hS.two.2.2.2 l ⟨hl,h'⟩).elim he hne)
  have hp : 0 < F := Nat.pos_of_ne_zero fun h₀ => by
    have h₁ := hS.two.2.1.2
    rw [h₀,zero_mul] at hf
    omega
  have hu := hS.two.2.1.motion hw
  have hv := Nat.le_of_mul_le_mul_left ((hu.le.trans hf)) hp
  unfold width
  omega

theorem funded (hw : X ≤ 2*(x.stock i+y.stock i))
    (he : (a.stock i : ℤ) = x.stock i + effect u i + (N : ℤ)*effect w i)
    (hu : 8*(effect u i).natAbs ≤ X)
    (hs : effect w i < 0 → 0 < N → X ≤ a.stock i) :
    X ≤ 4*(a.stock i + y.stock i) := by
  by_cases h : effect w i < 0 ∧ 0 < N
  · have := hs h.1 h.2
    omega
  have hz : 0 ≤ (N : ℤ)*effect w i := by
    by_cases hn : N = 0
    · simp [hn]
    exact mul_nonneg (by omega) (by omega)
  omega

end VASS.Ordinary.Raw.Reward.Closed
