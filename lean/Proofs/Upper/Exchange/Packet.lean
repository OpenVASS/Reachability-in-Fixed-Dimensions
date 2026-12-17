import Proofs.Upper.Exchange.Sum
import Proofs.Upper.Exchange.Choice

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset
variable {n m k p q a b t L M N : ℕ} {d g : ℕ → ℤ} {h u v : Trace}
    {x y : Bool} {f : ℕ → ℕ}
variable {I : Type} {s t : Finset I} {P Q : Packet} {A B : I → Packet}

@[simp] theorem horizontal_load (h : Trace) : load (horizontal h) = 1 := by
  unfold load horizontal
  cases h 0 <;> rfl

theorem inside_level (hh : Follows n d h) : Inside n d (horizontal h) := by
  intro k hk
  have he := sum_step hh hk
  unfold value at he
  change -((h 0).toNat : ℤ) ≤ score d (jump h) k ∧ score d (jump h) k ≤ ((!h 0).toNat : ℤ)
  have h₀ : (h k).toNat ≤ 1 := by cases h k <;> decide
  have h₁ : (h 0).toNat+(!h 0).toNat = 1 := by cases h 0 <;> rfl
  omega

theorem small_level (h : Trace) (n : ℕ) : Limited n 1 (horizontal h) :=
  ⟨(horizontal_load h).le,fun j _ => jump_le h j⟩

theorem Profile.data (hh : Profile n d g L P) :
    Inside n d P ∧ Limited n 1 P := by
  rcases hh with ⟨h,hh,rfl⟩|⟨hi,hl,_⟩
  · exact ⟨inside_level hh,small_level ..⟩
  · exact ⟨hi,hl⟩

theorem same (hh : Follows n d h) (hu : Same n d h u) :
    Coincide n d (horizontal u) (horizontal h) := by
  have h₁ := sum_step hh le_rfl
  have h₂ := sum_step hu.1 le_rfl
  simp only [value,hu.2.1,hu.2.2] at h₁ h₂
  refine ⟨by simp [horizontal,hu.2.1],by simp [horizontal,hu.2.1],?_⟩
  exact add_left_cancel (h₂.symm.trans h₁)

theorem unchanged (hi : Inside n d P) (hz : load P = 0) : Coincide n d 0 P := by
  have := hi n le_rfl
  unfold load at hz
  simp only [Coincide,Prod.fst_zero,Prod.snd_zero,score_null]
  omega

theorem admissible_zero : Admissible n d g L 0 := by
  simp [Admissible,Inside,Limited,load,Safe]

end VASS.Ordinary.Raw.Reward.Layers
