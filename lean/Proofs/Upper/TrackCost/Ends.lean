import Proofs.Upper.TrackCost.Runs

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}

theorem Layout.moves.ends (hm : G.moves s U X z) (hx : Follows X G s U) (hv : V ⊆ U) :
    X.ends G s V z = s.total fun t =>
      ∑ i ∈ V, (z t i * (X t).output i - z t i * (X t).input i) := by
  rw [Track.ends,total,sum_comm (s:=s.times)]
  apply sum_congr rfl
  intro i hi
  rw [← (parts_divide s (G.cut i)).sum]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hg,hu,hw,_⟩ := mem_parts.mp hr
  exact (hg.cancel (fun t => z t i * (X t).input i) (fun t => z t i * (X t).output i)
    (fun _ ht => hm.edge hx (hv hi) (hu.links ht) (hw _ ht))).symm

variable [Fintype O]

theorem Layout.moves.ends_eq (hm : G.moves s U X z) (hx : Follows X G s U) :
    X.ends G s U z = s.total fun t => z t ⬝ᵥ (X t).output - z t ⬝ᵥ (X t).input := by
  rw [hm.ends hx Subset.rfl]
  apply sum_congr rfl
  intro t ht
  dsimp only
  rw [dotProduct,dotProduct,← sum_sub_distrib]
  apply sum_subset (subset_univ _)
  intro i _ hi
  obtain ⟨hl,hr,_⟩ := hx.live _ ht i hi
  simp [hl,hr]

variable [Fintype I]

theorem Runs.ends_bound (hx : Runs X G s U A b) (hv : V ⊆ U) (hz : ∀ t ∈ s.times, ∀ i, |z t i| ≤ δ) :
    |X.ends G s V z| ≤ 2*δ*G.sum s V := by
  rw [Track.ends,Layout.sum,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [Span.fee,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r hr => ?_)
  obtain ⟨hg,hu,hw,_⟩ := mem_parts.mp hr
  have hl := hu.times hg.lo_mem
  have hh := hu.times hg.last_mem
  have he := ((hx.regular.steady _ (hv hi)).sub hu).eq hw hg.last_mem hg.lo_mem
  have a := mul_le_mul (hx.left i (hv hi) _ hl) (hz _ hl i) (abs_nonneg _) (hx.regular.nonneg _ (hv hi) _ hl)
  have b := mul_le_mul (hx.right i (hv hi) _ hh) (hz _ hh i) (abs_nonneg _) (hx.regular.nonneg _ (hv hi) _ hh)
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ((hx.valid _ hh).right i),
    abs_of_nonneg ((hx.valid _ hl).left i)]
  rw [he] at b
  linarith only [a,b]

theorem Runs.ends_nonpos (hx : Runs X G s U A b) (hstart : G.starts s U z)
    (hn : ∀ t ∈ s.times, ∀ i ∈ U, z t i ≤ 0) : X.ends G s U z ≤ 0 := by
  refine sum_nonpos fun i hi => sum_nonpos fun r hr => ?_
  have ht := (mem_parts.mp hr).2.1.times (mem_parts.mp hr).1.last_mem
  rw [hstart _ hi _ hr,zero_mul,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (hn _ ht _ hi) ((hx.valid _ ht).right i)

end VASS.Ordinary.Travel.Pricing
