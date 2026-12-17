import Proofs.Upper.RootStock.Extend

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

theorem Layout.roots_inside (hr : r.inside s) : G.roots s U ⊆ G.roots r U := by
  intro i hi
  obtain ⟨hi,hw⟩ := mem_roots.mp hi
  exact mem_roots.mpr ⟨hi,hw.sub hr⟩

theorem Layout.fixed.root (h : G.fixed s U z) (hi : i ∈ G.roots s U)
    (ht : t ∈ s.times) (ha : a ∈ s.times) : z t i = z a i :=
  (h _ (mem_roots.mp hi).1).eq (mem_roots.mp hi).2 ht ha

theorem Layout.moves.root_ends (hm : G.moves s U X z) (hx : Follows X G s U)
    (hs : s.good) (hp : P ⊆ G.roots s U) :
    X.ends G s P z = pairing P (z s.last) (X s.last).output -
      pairing P (z s.lo) (X s.lo).input := by
  rw [hm.ends hx (hp.trans (G.roots_sub s U)),total,sum_comm,pairing,pairing,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hu,hw⟩ := mem_roots.mp (hp hi)
  exact hs.cancel (fun t => z t i * (X t).input i) (fun t => z t i * (X t).output i)
    (fun t ht => hm.edge hx hu ht (hw t ht))

theorem pairing_eq (h : ∀ i ∈ P, y i = w i) (l : O → ℝ) :
    pairing P y l = pairing P w l :=
  sum_congr rfl fun i hi => congrArg (· * l i) (h i hi)

theorem Data.extension_le (A : Data) : A.extension ≤ A.comparison := by
  change A.extension ≤ (A.shiftBound + 3) * A.extension
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem Data.comparison_pos (A : Data) : 0 < A.comparison :=
  lt_of_lt_of_le (Nat.succ_pos _) A.extension_le

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Runs.root_pairing (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U)
    (hz : Admissible X G s U z) (hb : ∀ t ∈ s.times, ∀ i, |z t i| ≤ A.extension)
    (he : ∀ i ∈ P, z s.lo i = y i) (E : ℕ) :
    |pairing P y (X s.last).output - pairing P y (X s.lo).input| ≤
      A.comparison * X.bill G s (U \ P) E := by
  have hu := hp.trans (G.roots_sub s U)
  have he' (i) (hi : i ∈ P) : z s.last i = y i :=
    (hz.1.root (hp hi) hx.good.last_mem hx.good.lo_mem).trans (he i hi)
  rw [← pairing_eq he',← pairing_eq he (X s.lo).input,
    ← (hz.1.moves X).root_ends hx.toFollows hx.good hp]
  have heq : X.ends G s (U \ P) z + X.ends G s P z = X.ends G s U z :=
    sum_sdiff hu
  rw [eq_sub_of_add_eq' heq]
  refine (abs_sub ..).trans ?_
  have h₁ := hx.admissible_bound (Nat.cast_nonneg _) hb hz E
  have h₂ := hx.ends_bound (sdiff_subset (t:=P)) hb
  have h₃ := hx.load_nonneg E
  have h₄ := (hx.regular.sub (inside.refl s) (sdiff_subset (t:=P))).sum_nonneg
  have h₅ : 0 ≤ (A.extension:ℝ) := Nat.cast_nonneg _
  have h₆ : 0 ≤ (A.shiftBound:ℝ) := Nat.cast_nonneg _
  rw [Track.bill,show A.comparison = (A.shiftBound + 3) * A.extension from rfl]
  push_cast at h₁ ⊢
  linarith only [h₁,h₂,mul_nonneg h₅ h₃,mul_nonneg h₅ h₄,
    mul_nonneg h₆ (mul_nonneg h₅ h₄)]

end VASS.Ordinary.Travel.Pricing
