import Statements.RootHeight
import Proofs.Upper.PriceRise.Large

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

theorem Span.good.nonempty (hg : s.good) : s.times.Nonempty := ⟨_,hg.lo_mem⟩

namespace Track

theorem height_taken (X : Track d I J K O) (hg : s.good) (P : Finset O) :
    X.start s P = X.height s P ∨ ∃ t ∈ s.times, stock P (X t).output = X.height s P := by
  rw [height,dif_pos hg.nonempty]
  obtain ⟨t,ht,he⟩ := exists_mem_eq_sup' hg.nonempty (fun j => stock P (X j).output)
  rw [he]
  rcases le_total (stock P (X t).output) (X.start s P) with h|h
  · exact Or.inl (max_eq_left h).symm
  exact Or.inr ⟨t,ht,(max_eq_right h).symm⟩

theorem height_le (hg : s.good) (h₁ : X.start s P ≤ M₀)
    (h₂ : ∀ t ∈ s.times, stock P (X t).output ≤ M₀) : X.height s P ≤ M₀ := by
  rw [height,dif_pos hg.nonempty]
  exact max_le h₁ ((sup'_le_iff _ _).mpr h₂)

theorem start_le (X : Track d I J K O) (hg : s.good) (P : Finset O) :
    X.start s P ≤ X.height s P := by
  rw [height,dif_pos hg.nonempty]
  exact le_max_left _ _

theorem output_le (X : Track d I J K O) (ht : t ∈ s.times) (P : Finset O) :
    stock P (X t).output ≤ X.height s P := by
  rw [height,dif_pos (mem_good ht).nonempty]
  exact (le_sup' (fun a => stock P (X a).output) ht).trans (le_max_right _ _)

theorem finish_le (X : Track d I J K O) (hg : s.good) (P : Finset O) :
    X.finish s P ≤ X.height s P := X.output_le hg.last_mem P

end Track

namespace Follows

theorem stock_match (hx : Follows X G s U) (hp : P ⊆ G.roots s U) (ht : t ∈ s.links) :
    stock P (X t).output = stock P (X (t+1)).input := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨hi,hw⟩ := Layout.mem_roots.mp (hp hi)
  exact (hx.joins i hi t ht (hw t ht)).matchStock

theorem input_le (hx : Follows X G s U) (hp : P ⊆ G.roots s U) (ht : t ∈ s.times) :
    stock P (X t).input ≤ X.height s P := by
  rcases (mem_times.mp ht).1.eq_or_lt with he|he
  · subst t
    exact X.start_le (mem_good ht) P
  have h := mem_times.mp ht
  have hj : t-1 ∈ s.links := mem_links.mpr (by omega)
  simpa only [hx.stock_match hp hj,show t-1+1 = t by omega] using X.output_le (link_left hj) P

theorem height_sub (hx : Follows X G s U) (hp : P ⊆ G.roots s U) (hr : r.inside s) (hg : r.good) :
    X.height r P ≤ X.height s P :=
  Track.height_le hg (hx.input_le hp (hr.times hg.lo_mem))
    (fun _ ht => X.output_le (hr.times ht) _)

theorem height_bound (hx : Follows X G s U) (hg : s.good) (hp : P ⊆ G.roots s U) :
    X.height s P ≤ G.sum s P := by
  rw [Layout.sum_roots hg hp]
  refine Track.height_le hg (sum_le_sum fun i hi =>
    hx.left i (Layout.mem_roots.mp (hp hi)).1 _ hg.lo_mem) ?_
  intro t ht
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hw⟩ := Layout.mem_roots.mp (hp hi)
  exact (hx.right i hi t ht).trans_eq ((hx.regular.steady _ hi).eq hw ht hg.lo_mem)

end Follows

end VASS.Ordinary.Travel.Pricing
