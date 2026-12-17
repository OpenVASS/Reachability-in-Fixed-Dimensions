import Statements.WindowCost
import Proofs.Upper.PieceBudget.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}
    {α β ω : ℝ} {u₂ n₀ j₀ j₃ : ℕ} {χ ψ : ℕ → ℝ}

namespace Span

theorem clip_left (s r : Span) : (s.clip r).inside s := ⟨le_max_left ..,min_le_left ..⟩

theorem clip_right (s r : Span) : (s.clip r).inside r := ⟨le_max_right ..,min_le_right ..⟩

theorem clip_total (s r : Span) (χ : ℕ → ℝ) :
    (s.clip r).total χ = s.total (fun t => if t ∈ r.times then χ t else 0) := by
  have he : (s.clip r).times = s.times.filter (· ∈ r.times) := by
    ext t
    simp only [mem_filter,mem_times,clip,max_le_iff,lt_min_iff]
    tauto
  rw [total,total,he,sum_filter]

theorem divides.clip (hd : s.divides Q) (hr : r.inside s) (χ : ℕ → ℝ) :
    (∑ u ∈ Q, (u.clip r).total χ) = r.total χ := by
  have he : s.clip r = r := Span.ext (max_eq_right hr.1) (min_eq_right hr.2)
  simp only [clip_total,hd.total]
  rw [← clip_total,he]

theorem divides.fee (hd : s.divides Q) (hf : ∀ t ∈ s.times, 0 ≤ χ t)
    (g₀ : ℕ → Prop) :
    s.fee g₀ χ ≤ ∑ u ∈ Q, u.fee g₀ χ := by
  rw [fee_markers,← hd.total]
  apply sum_le_sum
  intro u hu
  have hi := (hd.1 u hu).2
  rw [fee_markers]
  apply total_mono
  intro t ht
  have h := hf t (hi.times ht)
  split
  next he =>
    rw [if_pos (he.imp_left (fun he => (mem_times.mp ht).1.antisymm
      (he.le.trans hi.1) |>.symm))]
  split
  · exact h
  exact le_rfl

end Span

theorem Layout.Regular.pieces (h : G.Regular s U) (hd : s.divides Q) :
    G.sum s U ≤ ∑ r ∈ Q, G.sum r U := by
  unfold Layout.sum
  rw [sum_comm (s:=Q)]
  exact sum_le_sum fun i hi => hd.fee (h.nonneg i hi) _

variable [Fintype I] [Fintype K] [Fintype O]

theorem Track.pieces (X : Track d I J K O) (h : G.Regular s U) (hd : s.divides Q) (E : ℕ) :
    X.bill G s U E ≤ ∑ r ∈ Q, X.bill G r U E := by
  simp only [Track.bill,sum_add_distrib,X.sum_load hd]
  exact add_le_add le_rfl (h.pieces hd)

theorem Cuts.bill (hr : G.Regular (Λ.band l j) U) (X : Track d I J K O) (E : ℕ) :
    X.bill G (Λ.band l j) U E ≤ Λ.bills X G U E l j := by
  have h := X.pieces hr (Λ.divides l j) E
  rw [sum_image Λ.injective.injOn] at h
  exact h

omit [Fintype O] in
theorem Cuts.cost (X : Track d I J K O) (hr : r.inside (Λ.band l j)) :
    (∑ i ∈ Ico l j, X.cost ((Λ.piece i).clip r)) = X.cost r := by
  have h := (Λ.divides l j).clip hr (fun t => (X t).cost)
  rw [sum_image Λ.injective.injOn] at h
  exact h

end VASS.Ordinary.Travel.Pricing
