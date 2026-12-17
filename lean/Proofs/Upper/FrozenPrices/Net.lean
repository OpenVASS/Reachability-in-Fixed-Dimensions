import Proofs.Upper.FrozenPrices.Exchange

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}

variable [Fintype I] [Fintype K] [Fintype O]

theorem Runs.site_net (hx : Runs X G s U A b) (hi : i ∈ U) (hr : r ∈ s.parts (G.cut i)) :
    |r.total (fun t => (X t).change i)| ≤
      r.total (fun t => (X t).fault i) + 2 * G.peak i r.lo := by
  obtain ⟨hg,hu,hw,_⟩ := mem_parts.mp hr
  have hl := hu.times hg.lo_mem
  have hh := hu.times hg.last_mem
  have he := ((hx.regular.steady _ hi).sub hu).eq hw hg.last_mem hg.lo_mem
  have hb : |(X r.last).output i - (X r.lo).input i| ≤ 2 * G.peak i r.lo := by
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg ((hx.valid _ hh).right _),abs_of_nonneg ((hx.valid _ hl).left _),two_mul]
    exact add_le_add ((hx.right _ hi _ hh).trans_eq he) (hx.left _ hi _ hl)
  have he' := hg.cancel (fun t => (X t).input i) (fun t => (X t).output i)
    (fun _ ht => (hx.joins _ hi _ (hu.links ht) (hw _ ht)).matchStock)
  have hd : |(X r.last).output i - (X r.lo).input i - r.total (fun t => (X t).change i)| ≤
      r.total (fun t => (X t).fault i) := by
    rw [← he',total,total,← sum_sub_distrib]
    exact abs_sum_le_sum_abs ..
  rw [abs_sub_comm] at hd
  refine le_trans ?_ (add_le_add hd hb)
  simpa using abs_add_le (r.total (fun t => (X t).change i) -
    ((X r.last).output i - (X r.lo).input i)) ((X r.last).output i - (X r.lo).input i)

theorem Runs.net_bound (hx : Runs X G s U A b) (hv : V ⊆ U) :
    X.net G s V ≤ X.discrepancy s V + 2*G.sum s V := by
  rw [Track.net,Track.discrepancy,Layout.sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← (parts_divide s (G.cut i)).total,Span.fee,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hr => hx.site_net (hv hi) hr

omit [Fintype O] in
theorem Track.discrepancy_nonneg (X : Track d I J K O) (s : Span) (V : Finset O) :
    0 ≤ X.discrepancy s V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

omit [Fintype O] in
theorem Track.net_nonneg (X : Track d I J K O) (G : Layout O) (s : Span) (V : Finset O) :
    0 ≤ X.net G s V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem Track.load_eq (h : Follows X G s U) (E : ℕ) :
    X.load s E = X.measure s E + X.discrepancy s U := by
  rw [Track.load,Track.measure,Track.discrepancy]
  simp only [Moment.load,total,sum_add_distrib]
  rw [add_comm,sum_comm (s:=U)]
  congr 1
  apply sum_congr rfl
  intro t ht
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  obtain ⟨hl,hr,_⟩ := h.live t ht i hi
  simp [Moment.fault,hl,hr,Track.change_zero h ht hi]

end VASS.Ordinary.Travel.Pricing
