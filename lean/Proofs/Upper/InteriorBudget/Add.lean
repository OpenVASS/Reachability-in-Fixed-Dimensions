import Proofs.Upper.InteriorBudget.Boundary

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
    {R₀ : ℕ → Finset O} {T : ℝ}
    {g : ℕ → Prop} {f : ℕ → ℝ} {Q : Finset Span}

variable [Fintype I] [Fintype K] [Fintype O]

theorem Runs.interior_nonneg (hx : Runs X G s U A b) (E : ℕ) :
    0 ≤ X.interior G s U E := add_nonneg (hx.load_nonneg E)
  (sum_nonneg fun i hi => boundaries_nonneg (hx.regular.nonneg i hi) _)

theorem Runs.interior_sum (hx : Runs X G s U A b) (hd : s.divides Q) (E : ℕ) :
    (∑ r ∈ Q, X.interior G r U E) ≤ 2*X.bill G s U E := by
  rw [Track.bill,mul_add,Layout.sum,mul_sum]
  simp only [Track.interior,Track.load,sum_add_distrib,hd.total]
  rw [sum_comm (s:=Q)]
  refine add_le_add (by simpa only [two_mul] using
    le_add_of_nonneg_right (a:=X.load s E) (hx.load_nonneg E)) ?_
  apply sum_le_sum
  intro i hi
  have h := hx.regular.nonneg i hi
  exact le_trans (hd.links_sum (f:=fun t => if G.cut i t then
      G.peak i t + G.peak i (t+1) else 0) (fun _ ht => boundary_nonneg h _ ht))
    (hx.good.boundaries_le h (hx.regular.steady i hi))

theorem Runs.bill_interior (hx : Runs X G s U A b) (hr : r.inside s) (hg : r.good)
    (hv : V ⊆ U) (hn : G.roots r V = ∅) (E : ℕ) :
    X.bill G r V E ≤ X.interior G s U E := by
  refine add_le_add (total_inside hr (fun _ ht => Moment.load_nonneg (hx.valid _ ht).count E))
    (le_trans ?_ (sum_le_sum_of_subset_of_nonneg hv
      (fun _ hi _ => boundaries_nonneg (hx.regular.nonneg _ hi) _)))
  apply sum_le_sum
  intro i hi
  have hw : ¬r.whole (G.cut i) := fun h => by
    have h' := (Layout.mem_roots.mpr ⟨hi,h⟩ : i ∈ G.roots r V)
    simp [hn] at h'
  have hf := hx.regular.nonneg _ (hv hi)
  exact (hg.fee_le (fun _ ht => hf _ (hr.times ht))
    ((hx.regular.steady i (hv hi)).sub hr) hw).trans (boundaries_mono hr hf _)

omit [Fintype O] in
theorem Track.sum_cost (X : Track d I J K O) (hd : s.divides Q) :
    (∑ r ∈ Q, X.cost r) = X.cost s := hd.total _

theorem Track.sum_load (X : Track d I J K O) (hd : s.divides Q) (E : ℕ) :
    (∑ r ∈ Q, X.load r E) = X.load s E := hd.total _

theorem Track.sum_bill (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) (E : ℕ) :
    (∑ r ∈ s.parts (G.split U), X.bill G r U E) = X.bill G s U E := by
  rw [Track.bill]
  simp only [Track.bill,sum_add_distrib,X.sum_load (parts_divide s _),Layout.pieces_sum]

end VASS.Ordinary.Travel.Pricing
