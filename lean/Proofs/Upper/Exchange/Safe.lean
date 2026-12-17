import Proofs.Upper.Exchange.Shortcut

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset
variable {n m k p q a b t L M N : ℕ} {d g : ℕ → ℤ} {h u v : Trace}
    {x y : Bool} {f : ℕ → ℕ}

theorem change_bit (hp : p ≤ q) (hh : h p ≠ h q) :
    ∃ i, p ≤ i ∧ i < q ∧ h i = h p ∧ h (i+1) = h q := by
  induction q, hp using Nat.le_induction with
  | base => contradiction
  | succ t ht ih =>
    by_cases he : h p = h t
    · exact ⟨t,ht,by omega,he.symm,rfl⟩
    have hu : h t = h (t+1) := by
      revert he hh;cases h p <;> cases h t <;> cases h (t+1) <;> simp
    obtain ⟨i,h₁,h₂,h₃,h₄⟩ := ih he
    exact ⟨i,h₁,by omega,h₃,h₄.trans hu⟩

theorem safe_top (hg : ∀ j < n, (g j).natAbs ≤ L)
    (ht : Top n d g x y h) (hh : Follows n d h) (h₀ : h 0 = x) (hn : h n = y) :
    Safe n g L (jump h) := by
  intro p q hp hq
  by_cases he : h p = h q
  · have := returns ht hh h₀ hn hp hq he
    omega
  obtain ⟨i,hi,hi',he',he''⟩ := change_bit hp he
  have h₁ := returns ht hh h₀ hn hi (by omega) he'.symm
  have h₂ := returns ht hh h₀ hn hi' hq he''
  have hu : jump h i = 1 := if_neg (by rw [he',he''];exact Ne.symm he)
  rw [score_next,hu,Int.natCast_one,one_mul] at h₂
  have := hg i (by omega)
  omega

def loss (_ : ℕ) : ℤ := -1

theorem compare (hg : ∀ j < n, (g j).natAbs ≤ L) (f : ℕ → ℕ)
    (hp : p ≤ q) (hq : q ≤ n) :
    ((score g f q - score g f p).natAbs : ℤ) ≤ (score loss f p - score loss f q)*L := by
  induction q, hp using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have h₁ := ih (by omega)
    have h₂ : (((f t : ℤ)*g t).natAbs : ℤ) ≤ (f t : ℤ)*L := by
      rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natCast_mul]
      exact mul_le_mul_of_nonneg_left (by have := hg t (by omega);omega) (by omega)
    rw [score_next,score_next loss,loss,mul_neg_one,← sub_add_eq_add_sub,
      ← sub_eq_add_neg,sub_sub_eq_add_sub,add_sub_right_comm,add_mul]
    have h₃ := Int.ofNat_le.mpr (Int.natAbs_add_le (score g f t - score g f p) ((f t : ℤ)*g t))
    rw [Int.natCast_add] at h₃
    exact h₃.trans (add_le_add h₁ h₂)

theorem cheap (hg : ∀ j < n, (g j).natAbs ≤ L)
    (ht : Top n d loss x y h) (hh : Follows n d h) (h₀ : h 0 = x) (hn : h n = y) :
    Safe n g L (jump h) ∧ score g (jump h) n ≤ L := by
  have h₁ := safe_top (L := 1) (fun _ _ => le_rfl) ht hh h₀ hn
  have aux (p q) (hp : p ≤ q) (hq : q ≤ n) : (score g (jump h) q - score g (jump h) p).natAbs ≤ L := by
    have h₂ := h₁ p q hp hq
    have h₃ : score loss (jump h) p - score loss (jump h) q ≤ 1 := by omega
    have := (compare hg (jump h) hp hq).trans
      (mul_le_of_le_one_left (by omega : (0 : ℤ) ≤ L) h₃)
    omega
  refine ⟨fun p q hp hq => by have := aux p q hp hq;omega,?_⟩
  have h₄ := aux 0 n (Nat.zero_le _) le_rfl
  rw [score_zero,sub_zero] at h₄
  omega

end VASS.Ordinary.Raw.Reward.Layers
