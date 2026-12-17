import Proofs.Upper.QuietPayment.Rapid
import Proofs.Upper.PaidAlphabet.Theorem

/-! A single rule covers the slow and rapid cases. The length parameter n
may be the current graph size. It is absent from the alphabet exponent. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {bs fs gs hs : List (Visit d P)} {l k j e f g : ℕ}
    {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : List (Stock d)}

theorem Quiet.slow (h : Regular T K x cs) (hp : Ledger.Paid T x (moves cs))
    (hc : MassCap T x cs β) (hb : β ≤ L * mass T x) : Quiet T n K L x cs := by
  refine ⟨h,?_⟩
  intro C hm
  apply (h.limit hc hm).trans
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg K)).trans
  rw [← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..))
    (mass_nonneg fun _ hi => hp.start hi)

theorem quiet_ranges : ∃ c, ∀ {d P : ℕ} (G : List (Arc d)) (A : Chunk d)
    (T : Finset (Fin d)) (n K : ℕ), 1 ≤ K → Retention G A P T K →
    let D := ratio c d P n K
    1 ≤ D ∧ Alphabet.RangeRule G A P T n K (Quiet T n K D) D := by
  obtain ⟨c,hc⟩ := advancer
  refine ⟨c,?_⟩
  intro d P G A T n K hk h D
  obtain ⟨he,ha⟩ := hc d P n
  refine ⟨Nat.mul_pos (by omega) (Nat.succ_pos _),?_⟩
  intro a b cs vs x hv hn hp hg hr
  obtain ⟨β,hb,hs|⟨R,hr,hb',hf⟩⟩ := hr
  · rw [moves_append] at hp
    exact .inl (Quiet.slow hg.left hp.first hb hs)
  right
  rintro bs us ds Ω rfl hu hd hs
  exact Quiet.rapid hk h ha hv hn hp hg hb hr hb' hf hu hd hs

end VASS.Ordinary.Raw.Terminal.Outer
