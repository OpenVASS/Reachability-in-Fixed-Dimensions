import Proofs.Upper.Transverse.Width

namespace VASS.Ordinary.Raw.Reward.Transverse

open Chain Travel Journey
variable {d L M N B D E F K T X R H W P Q S A U V Y Z p q r b : ℕ} {J : Journey d}
    {G H' w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {x y z a : Config d} {σ : ℤ}

theorem funds (hw : W ≤ P*work x i j ∨ W ≤ P*work y i j)
    (he : ∀ l, l ≠ i → l ≠ j → BothSigns G l →
      W ≤ max (x.stock l) (y.stock l))
    (hd : distance (⟨G,w,x,y⟩ : Journey d) ≤ S*W)
    (hK : S*(P+1) ≤ K) :
    FundedEnd ⟨G,w,x,y⟩ K := by
  have hm (l) (h : Unfunded (⟨G,w,x,y⟩ : Journey d) K l) :
      (P+1) * max (x.stock l) (y.stock l) < W := by
    by_contra! hn
    have h₁ := Nat.mul_le_mul_left S hn
    rw [← mul_assoc] at h₁
    exact h.2.not_ge (hd.trans (h₁.trans (Nat.mul_le_mul_right _ hK)))
  have ht (l) (h : Unfunded (⟨G,w,x,y⟩ : Journey d) K l) : l = i ∨ l = j := by
    by_contra! hh
    exact (hm _ h).not_ge ((he _ hh.1 hh.2 h.1).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hn (l) (hl : W ≤ P*x.stock l ∨ W ≤ P*y.stock l) :
      ¬Unfunded (⟨G,w,x,y⟩ : Journey d) K l := by
    intro h
    have h' : W ≤ P*max (x.stock l) (y.stock l) :=
      hl.elim (fun e => e.trans (Nat.mul_le_mul_left _ (le_max_left ..)))
        (fun e => e.trans (Nat.mul_le_mul_left _ (le_max_right ..)))
    exact (hm _ h).not_ge (h'.trans (Nat.mul_le_mul_right _ (by omega)))
  have hx (z : Config d) (h : W ≤ P*work z i j) : W ≤ P*z.stock i ∨ W ≤ P*z.stock j := by
    rcases le_total (z.stock i) (z.stock j) with h₁|h₁
    · exact .inr (by simpa [work,max_eq_right h₁] using h)
    · exact .inl (by simpa [work,max_eq_left h₁] using h)
  have hh := hw.imp (hx x) (hx y)
  have h₀ : (W ≤ P*x.stock i ∨ W ≤ P*y.stock i) ∨
      (W ≤ P*x.stock j ∨ W ≤ P*y.stock j) := by tauto
  rcases h₀ with h|h
  · exact ⟨j,fun l hl => (ht _ hl).resolve_left (by rintro rfl;exact hn _ h hl)⟩
  · exact ⟨i,fun l hl => (ht _ hl).resolve_right (by rintro rfl;exact hn _ h hl)⟩

theorem pay {m n t : ℕ} {a b g h e f : ℤ}
    (ha : 0 < a) (ha' : a.natAbs ≤ L)
    (hu : (t : ℤ) = m+e) (hv : (n : ℤ) = t+f)
    (hu' : (a*e - b*g).natAbs ≤ S) (hv' : (a*f - b*h).natAbs ≤ S)
    (hg : ((L*N+S : ℕ) : ℤ) ≤ g) (hh : ((L*N+S : ℕ) : ℤ) ≤ h)
    (hz : b = 0 → N+S ≤ max m n) : N ≤ t := by
  rcases lt_trichotomy b 0 with hb|hb|hb
  · have h₁ : h ≤ -(b*h) := by
      rw [← neg_mul]
      exact le_mul_of_one_le_left (by omega) (by omega)
    have h₂ : 0 ≤ a*n := by positivity
    rw [hv,mul_add] at h₂
    have h₃ : a*t ≤ ((L*t : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    by_contra! hn
    have := Nat.mul_lt_mul_of_pos_left hn (by omega : 0 < L)
    omega
  · have h₁ := hz hb
    rw [hb,zero_mul,sub_zero] at hu' hv'
    have he := Int.natAbs_mul a e
    have hf := Int.natAbs_mul a f
    have := Nat.le_mul_of_pos_left e.natAbs (by omega : 0 < a.natAbs)
    have := Nat.le_mul_of_pos_left f.natAbs (by omega : 0 < a.natAbs)
    omega
  · have h₁ : g ≤ b*g := le_mul_of_one_le_left (by omega) (by omega)
    have h₂ : 0 ≤ a*m := by positivity
    have h₃ : a*t ≤ ((L*t : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [hu,mul_add] at h₃
    by_contra! hn
    have := Nat.mul_lt_mul_of_pos_left hn (by omega : 0 < L)
    omega

end VASS.Ordinary.Raw.Reward.Transverse
