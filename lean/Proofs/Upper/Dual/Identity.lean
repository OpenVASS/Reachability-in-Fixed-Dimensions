import Proofs.Upper.Dual.Alternative

/-! The alternative can be used at arbitrary real designations. Its
coefficient identity automatically holds for every choice of variables. -/

namespace VASS.Linear

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    {L : J → I → ℤ} {O : T → I → ℤ} {μ : J → ℤ} {α : I → ℕ} {β : T → ℕ}

theorem sum_evaluate (μ : J → ℤ) (L : J → I → ℤ) (w : I → ℝ) :
    ∑ j, (μ j : ℝ)*evaluate (L j) w =
      ∑ i, ((∑ j, μ j * L j i : ℤ) : ℝ) * w i := by
  simp only [evaluate,Finset.mul_sum,Int.cast_sum,Int.cast_mul,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem dual_identity : DualIdentity := by
  intro I J T _ _ _ L O μ α β h w
  have he := sum_evaluate (fun t => (β t : ℤ)) O w
  simp only [Int.cast_natCast] at he
  rw [sum_evaluate,he,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h.2,Int.cast_add,Int.cast_natCast,add_mul]

omit [Fintype J] [Fintype T] in
theorem Strict.real {x : I → ℕ} (h : Strict L O x) :
    RealStrict L O (fun i => (x i : ℝ)) := by
  have e (a : I → ℤ) : evaluate a (fun i => (x i : ℝ)) = (read a x : ℝ) := by
    simp [read,evaluate]
  refine ⟨fun i => Nat.cast_nonneg _,fun j => ?_,fun t => ?_⟩
  · rw [e,h.1,Int.cast_zero]
  · rw [e]
    exact_mod_cast h.2 t

theorem Certificate.excludes (h : Certificate L O μ α β) {w : I → ℝ}
    (hw : RealStrict L O w) : False := by
  obtain ⟨t,ht⟩ := h.1
  have ha : 0 ≤ ∑ i, (α i : ℝ)*w i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw.1 i)
  have hb : 0 < ∑ s, (β s : ℝ)*evaluate (O s) w := by
    exact Finset.sum_pos' (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw.2.2 i).le)
      ⟨t,Finset.mem_univ _,mul_pos (by exact_mod_cast ht) (hw.2.2 t)⟩
  have e := dual_identity L O μ α β h w
  simp only [hw.2.1,mul_zero,Finset.sum_const_zero] at e
  exact (add_pos_of_nonneg_of_pos ha hb).ne e

theorem RealStrict.integral {w : I → ℝ} (hw : RealStrict L O w) :
    ∃ x, Strict L O x := by
  classical
  let M := 1 + (∑ j, ∑ i, (L j i).natAbs) + ∑ t, ∑ i, (O t i).natAbs
  have hl : Fits M L := by
    intro j i
    have h₁ := Finset.single_le_sum (f := fun i => (L j i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (f := fun j => ∑ i, (L j i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    dsimp only at h₁ h₂
    unfold M;omega
  have ho : Fits M O := by
    intro j i
    have h₁ := Finset.single_le_sum (f := fun i => (O j i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (f := fun j => ∑ i, (O j i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    dsimp only at h₁ h₂
    unfold M;omega
  rcases strict_alternative L O M (by unfold M;omega) hl ho with
    ⟨x,hx,_⟩ | ⟨μ,α,β,h,_⟩
  · exact ⟨x,hx⟩
  · exact (h.excludes hw).elim

end VASS.Linear
