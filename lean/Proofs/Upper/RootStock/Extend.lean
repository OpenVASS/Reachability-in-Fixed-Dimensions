import Proofs.Upper.RootStock.Tests

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}
    {l u' : O → ℝ} {c : ℝ}
    {f : Layout.Key s O → ℝ}

open Track

variable [Fintype I] [Fintype O] [DecidableEq O] [Fintype K]

theorem Runs.extension (hx : Runs X G s U A b) (hn : G.Nested s U) (ht : t ∈ s.times)
    (hp : P ⊆ U) (hd : 0 ≤ δ) (hl : ∀ i ∈ P, l i ≤ δ) (hu : ∀ i ∈ P, -u' i ≤ δ)
    (hy : y ∈ X.rows G s U P t) (hm : ∀ i ∈ P, l i ≤ y i ∧ y i ≤ u' i) :
    ∃ z, Admissible X G s U z ∧ (∀ i ∈ P, l i ≤ z t i ∧ z t i ≤ u' i) ∧
      ∀ a ∈ s.times, ∀ i, |z a i| ≤ A.extension * δ := by
  obtain ⟨z,hz,he⟩ := mem_rows.mp hy
  obtain ⟨f,hf⟩ := hz.1.pack
  have ha : Admissible X G s U (G.unpack s f) :=
    ⟨G.fixed_unpack s f U,fun _ h => hx.agree_sites h (hz.2 _ h) (hf _ h)⟩
  have hb (i) (hi : i ∈ P) : l i ≤ G.unpack s f t i ∧ G.unpack s f t i ≤ u' i := by
    rw [hf t ht i (hp hi), he i hi]
    exact hm i hi
  have hs := hn.shape univ (bandDate s K I P t) A.width hx.card
    (by rintro (a|i) _; exact a.1.1.property; exact ht)
  have h₁ : ∀ a, bandValue s K I P l a ≤ δ := by
    rintro (a|i)
    · exact hd
    · exact hl _ i.property
  have h₂ : ∀ a, -bandValue s K I P u' a ≤ δ := by
    rintro (a|i)
    · simpa [bandValue] using hd
    · exact hu _ i.property
  obtain ⟨w,hw,hw'⟩ := bands hs (hx.tests_fit P t) (hx.tests_outside hp t) hd h₁ h₂
    (test_values.mpr ⟨ha,hb⟩)
  obtain ⟨h,h'⟩ := (test_values (U:=U)).mp hw
  exact ⟨_,h,h',fun _ _ _ => (hw' _).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_succ _)) hd)⟩

theorem Runs.extension_eq (hx : Runs X G s U A b) (hn : G.Nested s U) (ht : t ∈ s.times)
    (hp : P ⊆ U) (hy : y ∈ X.rows G s U P t) (hm : ∀ i ∈ P, |y i| ≤ 1) :
    ∃ z, Admissible X G s U z ∧ (∀ i ∈ P, z t i = y i) ∧
      ∀ a ∈ s.times, ∀ i, |z a i| ≤ A.extension := by
  obtain ⟨z,hz,he,hb⟩ := hx.extension hn ht hp zero_le_one
    (fun i hi => (abs_le.mp (hm i hi)).2) (fun i hi => neg_le.mp (abs_le.mp (hm i hi)).1)
    hy (fun _ _ => ⟨le_rfl,le_rfl⟩)
  exact ⟨z,hz,fun i hi => le_antisymm (he i hi).2 (he i hi).1,by simpa using hb⟩

theorem PositiveShift.bounded (hx : Runs X G s U A b) (hn : G.Nested s U)
    (hp : P ⊆ U) (h : PositiveShift X G s U P) :
    ∃ z, Admissible X G s U z ∧ (∀ i ∈ P, 1 ≤ z s.lo i) ∧
      ∀ a ∈ s.times, ∀ i, |z a i| ≤ A.extension := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨q,hq,he',hb⟩ := hx.extension (l:=fun _ => 1) (u':=z s.lo) hn hx.good.lo_mem hp
    zero_le_one (fun _ _ => le_rfl) (fun i hi => by linarith only [he i hi])
    (hz.mem P s.lo) (fun i hi => ⟨he i hi,le_rfl⟩)
  exact ⟨q,hq,fun i hi => (he' i hi).1,by simpa using hb⟩

end VASS.Ordinary.Travel.Pricing
