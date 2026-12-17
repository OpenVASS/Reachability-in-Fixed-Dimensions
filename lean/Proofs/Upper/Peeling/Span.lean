import Proofs.Upper.Peeling.Level

namespace VASS.Ordinary.Raw.Reward.Layers.Peel

open Finset
variable {n k j p q T L M N X Y x y : ℕ} {d g : ℕ → ℤ}
    {m r z : ℕ → ℕ} {h : Trace} {P Q : Packet} {a b : ℤ}

theorem score_eq {u v : ℕ → ℕ} (hk : k ≤ n) (h : ∀ j < n, u j = v j) :
    score d u k = score d v k := by
  exact sum_congr rfl fun j hj => by rw [h j ((mem_range.mp hj).trans_le hk)]

theorem span {v : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hx : -(T : ℤ) ≤ left p x v) (hy : -(T : ℤ) ≤ right q y v) :
    -((x+T : ℕ) : ℤ) ≤ v ∧ v ≤ ((y+T : ℕ) : ℤ) := by
  unfold left at hx
  unfold right at hy
  rcases le_total v 0 with hv|hv
  · have h : (p : ℤ)*v ≤ v := by
      simpa using mul_le_mul_of_nonpos_right (by omega : (1 : ℤ) ≤ p) hv
    omega
  · have h : v ≤ (q : ℤ)*v := le_mul_of_one_le_left hv (by omega)
    omega

theorem bound (hp : 0 < p) (hq : 0 < q) (hs : Steps n d)
    (h₁ : Allows n T p q X Y d m) (h₂ : Protects n T p q X Y d m x y r)
    (h₃ : ∀ k < n, d k = 0 → r k = 0) (hk : k < n) :
    r k ≤ x+y+T+T := by
  have limits (l) (hl : l ≤ n) :
      -((x+T : ℕ) : ℤ) ≤ score d r l ∧ score d r l ≤ ((y+T : ℕ) : ℤ) := by
    obtain ⟨ha,hb⟩ := h₁ l hl
    obtain ⟨hc,hd⟩ := h₂ l hl
    exact span hp hq (by omega) (by omega)
  have h₄ := limits k hk.le
  have h₅ := limits _ hk
  rw [score_next] at h₅
  rcases hs _ hk with h|h|h
  · rw [h,mul_neg_one] at h₅;omega
  · rw [h₃ _ hk h];omega
  · rw [h,mul_one] at h₅;omega

end VASS.Ordinary.Raw.Reward.Layers.Peel
