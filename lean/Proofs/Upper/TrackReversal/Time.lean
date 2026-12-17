import Statements.TrackReversal
import Proofs.Upper.WindowCost.Theorem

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

theorem back_eq (ht : t ∈ s.times) : s.back t = s.lo + s.last - t :=
  if_pos ht

theorem edge_eq (ht : t ∈ s.links) : s.edge t = s.lo + s.last - (t+1) :=
  if_pos ht

theorem back_mem (ht : t ∈ s.times) : s.back t ∈ s.times := by
  rw [back_eq ht]
  simp only [last,mem_times] at *
  omega

theorem edge_mem (ht : t ∈ s.links) : s.edge t ∈ s.links := by
  rw [edge_eq ht]
  simp only [last,mem_links] at *
  omega

@[simp] theorem back_back (s : Span) (t : ℕ) : s.back (s.back t) = t := by
  by_cases ht : t ∈ s.times
  · rw [back_eq (back_mem ht),back_eq ht]
    have := le_last ht
    omega
  simp [back,ht]

@[simp] theorem edge_edge (s : Span) (t : ℕ) : s.edge (s.edge t) = t := by
  by_cases ht : t ∈ s.links
  · rw [edge_eq (edge_mem ht),edge_eq ht]
    have := le_last (link_right ht)
    omega
  simp [edge,ht]

theorem good.back_lo (hs : s.good) : s.back s.lo = s.last := by
  rw [back_eq hs.lo_mem]
  omega

theorem good.back_last (hs : s.good) : s.back s.last = s.lo := by
  rw [back_eq hs.last_mem]
  omega

theorem back_left (ht : t ∈ s.links) : s.back t = s.edge t + 1 := by
  rw [back_eq (link_left ht),edge_eq ht]
  have := le_last (link_right ht)
  omega

theorem back_right (ht : t ∈ s.links) : s.back (t+1) = s.edge t := by
  rw [back_eq (link_right ht),edge_eq ht]

theorem sum_back (s : Span) (χ : ℕ → ℝ) :
    s.total (fun t => χ (s.back t)) = s.total χ :=
  sum_bij' (fun i _ => s.back i) (fun i _ => s.back i)
    (fun _ ht => back_mem ht) (fun _ ht => back_mem ht)
    (fun _ _ => back_back ..) (fun _ _ => back_back ..) (fun _ _ => rfl)

theorem sum_edge (s : Span) (χ : ℕ → ℝ) :
    (∑ t ∈ s.links, χ (s.edge t)) = ∑ t ∈ s.links, χ t :=
  sum_bij' (fun i _ => s.edge i) (fun i _ => s.edge i)
    (fun _ ht => edge_mem ht) (fun _ ht => edge_mem ht)
    (fun _ _ => edge_edge ..) (fun _ _ => edge_edge ..) (fun _ _ => rfl)

theorem fee_back (hg : s.good) (he : s.steady g₀ χ) :
    s.fee (fun t => g₀ (s.edge t)) (fun t => χ (s.back t)) = s.fee g₀ χ := by
  rw [hg.fee_first,hg.fee_last he,hg.back_lo,← s.sum_edge (fun t => if g₀ t then χ t else 0)]
  exact congrArg (_ + ·) (sum_congr rfl fun _ ht => by simp only [back_right ht])

end Span

end VASS.Ordinary.Travel.Pricing
