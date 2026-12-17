import Proofs.Upper.Peeling.Slack
import Proofs.Upper.Peeling.Span
import Proofs.Upper.Peeling.Family
import Mathlib.Tactic.Ring

namespace VASS.Ordinary.Raw.Reward.Layers.Peel

open Finset
variable {n k j p q T L M N X Y x y : ℕ} {d g : ℕ → ℤ}
    {m r z : ℕ → ℕ} {h : Trace} {P Q : Packet} {a b : ℤ}

theorem stock (hp : 0 < p) (hq : 0 < q) (hN : N = (offset T p X+offset T q Y).toNat)
    (a : ℤ) (ha : a = offset T p X) (hz : z = clamp a N d m) :
    ∃ x y, X = x+p*z 0 ∧ Y = y+q*(N-z 0) ∧
    x+y ≤ (p+q)*(T+T+T+T+2) := by
  have he : z 0 = min N (offset T p X+0).toNat := by simp [hz,clamp,ha]
  have h₀ := peer hN he
  rw [add_zero] at he
  rw [sub_zero] at h₀
  have nonneg (p X : ℕ) : -((T+T : ℕ) : ℤ) ≤ offset T p X := by
    have := Nat.zero_le (X/p)
    unfold offset
    omega
  obtain ⟨x,hx,hx'⟩ := startup hp (nonneg q Y) hN he
  have hN' : N = (offset T q Y+offset T p X).toNat := by rw [add_comm];exact hN
  obtain ⟨y,hy,hy'⟩ := startup hq (nonneg p X) hN' h₀
  exact ⟨x,y,hx,hy,by rw [add_mul];exact Nat.add_le_add hx' hy'⟩

theorem guard (hp : 0 < p) (hq : 0 < q) (hN : N = (offset T p X+offset T q Y).toNat)
    (hz : z = clamp (offset T p X) N d m)
    (hx : X = x+p*z 0) (hy : Y = y+q*(N-z 0))
    (he : ∀ k ≤ n, score d m k = score d r k + ((z k : ℤ)-z 0)) :
    Protects n T p q X Y d m x y r := by
  intro k hk
  have h₁ := covers hp (show z k = min N (offset T p X + score d m k).toNat by rw [hz];rfl)
  have h₂ := covers hq (v := -score d m k) (k := N-z k) (N := N) (X := Y) (T := T)
    (by rw [← sub_eq_add_neg];exact peer hN (by rw [hz];rfl))
  have h₃ := ceiling (offset T p X) N d m k
  have h₄ := ceiling (offset T p X) N d m 0
  rw [← hz] at h₃ h₄
  simp only [left,mul_neg,← sub_eq_add_neg] at h₂
  refine ⟨h₁.trans (le_of_eq ?_),h₂.trans (le_of_eq ?_)⟩
  · rw [left,left,he _ hk,hx,Nat.cast_add,Nat.cast_mul]
    ring
  · rw [right,he _ hk,hy,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₄,Nat.cast_sub h₃]
    ring

end VASS.Ordinary.Raw.Reward.Layers.Peel
