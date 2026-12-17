import Proofs.Upper.Exchange.Score

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset
variable {n m k p q a b t L M N : ℕ} {d g : ℕ → ℤ} {h u v : Trace}
    {x y : Bool} {f : ℕ → ℕ}

def bypass (h : Trace) (p q : ℕ) : Trace :=
  fun i => if p < i ∧ i < q then h p else h i

theorem inside (he : h p = h q) (hl : p ≤ t) (hr : t ≤ q) :
    bypass h p q t = h p := by
  unfold bypass
  split
  · rfl
  · rcases (show t = p ∨ t = q by omega) with rfl|rfl <;> simp [he]

theorem outside (ht : t < p ∨ q ≤ t) :
    bypass h p q t = h t ∧ bypass h p q (t+1) = h (t+1) := by
  exact ⟨if_neg (by omega),if_neg (by omega)⟩

theorem follow (hh : Follows n d h) (he : h p = h q) :
    Follows n d (bypass h p q) := by
  intro i hi hd
  by_cases ht : i < p ∨ q ≤ i
  · obtain ⟨h₁,h₂⟩ := outside (h := h) ht
    rw [h₁,h₂] at hd
    simpa only [value,h₁,h₂] using hh i hi hd
  have h₁ := inside he (t := i) (by omega) (by omega)
  have h₂ := inside he (t := i+1) (by omega) (by omega)
  exact False.elim (hd (h₂.trans h₁.symm))

theorem jump_out (h : Trace) (ht : t < p ∨ q ≤ t) :
    jump (bypass h p q) t = jump h t := by
  obtain ⟨h₁,h₂⟩ := outside (h := h) ht
  simp [jump,h₁,h₂]

theorem bypass_score (g : ℕ → ℤ) (hp : p ≤ q) (he : h p = h q) (hn : q ≤ n) :
    score g (jump (bypass h p q)) n = score g (jump h) p + score g (jump h) n -
      score g (jump h) q := by
  have h₁ : score g (jump (bypass h p q)) p = score g (jump h) p := by
    exact sum_congr rfl fun i hi => by rw [jump_out h (.inl (mem_range.mp hi))]
  have h₂ : ∀ t, p ≤ t → t ≤ q → score g (jump (bypass h p q)) t = score g (jump h) p := by
    intro t ht hq
    induction t, ht using Nat.le_induction with
    | base => exact h₁
    | succ i hi ih =>
      have hz : jump (bypass h p q) i = 0 := by
        rw [jump,inside he hi (by omega),inside he (by omega) hq,if_pos rfl]
      rw [score_next,hz,ih (by omega)]
      simp
  induction n, hn using Nat.le_induction with
  | base => rw [h₂ q hp le_rfl];omega
  | succ i hi ih =>
    rw [score_next,score_next g (jump h) i,jump_out h (.inr hi),ih]
    omega

theorem returns (ht : Top n d g x y h) (hh : Follows n d h) (h₀ : h 0 = x)
    (hn : h n = y) (hp : p ≤ q) (hq : q ≤ n) (he : h p = h q) :
    score g (jump h) p ≤ score g (jump h) q := by
  have hs := (ht _ (follow hh he) (by simp [bypass,h₀])
    (by simpa [bypass,show ¬n < q by omega] using hn)).2.2.2
  rw [bypass_score g hp he hq] at hs
  omega

end VASS.Ordinary.Raw.Reward.Layers
