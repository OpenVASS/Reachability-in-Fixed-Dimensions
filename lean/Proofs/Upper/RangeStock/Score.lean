import Statements.RangeStock
import Proofs.Upper.RequestStock.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {M : Stock d} {f : ℝ → ℕ} {g : Stock d → ℝ}

namespace Mark

noncomputable def low (T : Finset (Fin d)) (M : Stock d) (α : ℝ) :=
  T.filter (fun i => M i ≤ α)

noncomputable def score (T : Finset (Fin d)) (M : Stock d) (L : ℕ) (α : ℝ) :=
  (low T M α).card + (low T M (L*α)).card

theorem le (T : Finset (Fin d)) (M : Stock d) (α : ℝ) : low T M α ⊆ T :=
  Finset.filter_subset _ _

theorem mono (h : α ≤ β) : low T M α ⊆ low T M β := by
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,he.trans h⟩

theorem total (T : Finset (Fin d)) (M : Stock d) (L : ℕ) (α : ℝ) :
    score T M L α ≤ 2*T.card := by
  rw [score,two_mul]
  exact Nat.add_le_add (Finset.card_le_card (le ..)) (Finset.card_le_card (le ..))

theorem monotone (T : Finset (Fin d)) (M : Stock d) (L : ℕ) :
    Monotone (score T M L) := by
  intro a b h
  exact Nat.add_le_add (Finset.card_le_card (mono h)) (Finset.card_le_card
    (mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))))

/-- With both counts unchanged, a rise by more than L skips both
thresholds of every maximum that was above the entering mass. -/
theorem gap (hab : α ≤ β) (hf : score T M L β ≤ score T M L α)
    (h : L*α < β) (hi : i ∈ T \ low T M α) : L*β < M i := by
  have s := mono (T := T) (M := M) hab
  have t := mono (T := T) (M := M) (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg L))
  have h₁ := Finset.card_le_card s
  have h₂ := Finset.card_le_card t
  unfold score at hf
  have e₁ := Finset.eq_of_subset_of_card_le s (by omega)
  have e₂ := Finset.eq_of_subset_of_card_le t (by omega)
  obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hi
  by_contra! he
  have hu : i ∈ low T M (L*β) := Finset.mem_filter.mpr ⟨ht,he⟩
  rw [← e₂] at hu
  apply hn
  rw [e₁]
  exact Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp hu).2.trans h.le⟩

end Mark
end Retain
end VASS.Ordinary.Raw.Terminal
