import Statements.WindowRise
import Proofs.Upper.TrackReversal.Rise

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

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

namespace Pieces

theorem time (h : Pieces X G s U P A m C B L₀ φ Λ n) (hj : j < n) : Λ.time j ∈ s.times :=
  (h.greedy.piece hj).times (Λ.valid j).lo_mem

theorem order (h : Pieces X G s U P A m C B L₀ φ Λ n) (ha : a ∈ s.times) (ht : t ∈ s.times)
    (he : a ≤ t) (hi : i ∈ P) : (X a).price i ≤ (X t).price i :=
  h.runs.toFollows.root_le (h.root hi) ha ht he

theorem many (h : Pieces X G s U P A m C B L₀ φ Λ n) (hj : l+p < n)
    (hf : ∀ t ∈ (Λ.band l (l+p+1)).times, x ≤ φ t) (hi : i ∈ P) :
    (p:ℝ)*(x/C^2) ≤ (X (Λ.time (l+p))).price i - (X (Λ.time l)).price i := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hj' : l+p+1 < n := hj
    obtain ⟨t,ht,he⟩ := h.greedy.rise h.runs.toFollows h.root hj' hi
    have hh := ih (by omega) (fun t ht => hf t ((Λ.sub le_rfl (by omega)).times ht))
    have hm := hf _ ((Λ.more_sub (by omega) (by omega)).times ht)
    rw [Nat.cast_succ,show l+p.succ = l+p+1 by omega]
    linarith only [hh,he,div_le_div_of_nonneg_right hm (sq_nonneg C)]

theorem many_after (h : Pieces X G s U P A m C B L₀ φ Λ n) (hj : l+p < n)
    (hf : ∀ t ∈ s.times, Λ.time l ≤ t → x ≤ φ t) (ht : t ∈ s.times)
    (he : Λ.time (l+p) ≤ t) (hi : i ∈ P) :
    (p:ℝ)*(x/C^2) ≤ (X t).price i - (X (Λ.time l)).price i := by
  have hm (a) (ha : a ∈ (Λ.band l (l+p+1)).times) :=
    hf a ((h.greedy.band hj l).times ha) (Cuts.mem_band.mp ha).1
  exact (h.many hj hm hi).trans (sub_le_sub
    (h.order (h.time hj) ht he hi) le_rfl)

theorem lower (h : Pieces X G s U P A m C B L₀ φ Λ n) (ha : X.above s P (-1)) (ht : t ∈ s.times) (hi : i ∈ P) :
    -1 ≤ (X t).price i := h.runs.toFollows.above h.root ha ht hi

theorem low (h : Pieces X G s U P A m C B L₀ φ Λ n) (hz : ¬ PositiveShift X G s U P) (ht : t ∈ s.times) :
    ∃ i ∈ P, (X t).price i ≤ φ t :=
  (h.gauge.near t ht).low_site ht h.root hz

end Pieces

end VASS.Ordinary.Travel.Pricing
