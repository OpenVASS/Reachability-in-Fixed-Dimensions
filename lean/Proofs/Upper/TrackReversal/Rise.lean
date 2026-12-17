import Statements.ShiftedRise
import Proofs.Upper.TrackReversal.Theorem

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

variable [Fintype I] [Fintype O]

theorem Close.reverse (hc : Close X G s U P (s.back t) x) :
    Close (X.reverse s) (G.reverse s) s U P t x := by
  obtain ⟨z,hz,h⟩ := hc
  refine ⟨_,hz.neg.reverse,fun i hi => ?_⟩
  change |-(X (s.back t)).price i - -z (s.back t) i| ≤ x
  rw [neg_sub_neg,abs_sub_comm]
  exact h i hi

variable [Fintype K] [DecidableEq O]

theorem Limits.forward (h : Limits A m C) (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U) (hb : b ≤ m)
    (hq : m ≤ q) (hy : 1 ≤ y) (he : y ≤ x)
    (hg : ∀ i ∈ P, (q+1)*x ≤ (X s.last).price i - (X s.lo).price i)
    (hc : Close X G s U P s.lo x) :
    q*y*X.finish s P ≤ C^4*(max (X.cost s) 0 +
      y*X.start s P + q*y*X.bill G s (U \ P) A.precision) := by
  obtain ⟨z,hz,hc⟩ := hc
  refine h.large_rise (X:=X.shift (-z)) hh (hx.shift hz.neg) hn hp hb hq hy he hc ?_
  intro i hi
  change q*x ≤ (X s.last).price i + -z s.last i
  rw [hz.1.root (hp hi) hx.good.last_mem hx.good.lo_mem]
  linarith only [(abs_le.mp (hc i hi)).1,hg i hi]

theorem Limits.backward (h : Limits A m C) (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U) (hb : b ≤ m)
    (hq : m ≤ q) (hy : 1 ≤ y) (he : y ≤ x)
    (hg : ∀ i ∈ P, (q+1)*x ≤ (X s.last).price i - (X s.lo).price i)
    (hc : Close X G s U P s.last x) :
    q*y*X.start s P ≤ C^4*(max (X.cost s) 0 +
      y*X.finish s P + q*y*X.bill G s (U \ P) A.precision) := by
  have h₁ : ∀ i ∈ P, (q+1)*x ≤
      (X.reverse s s.last).price i - (X.reverse s s.lo).price i := by
    intro i hi
    simp only [Track.reverse,Moment.reverse,hx.good.back_last,hx.good.back_lo,Pi.neg_apply,
      neg_sub_neg]
    exact hg i hi
  rw [← hx.good.back_lo] at hc
  have h₂ := h.forward hh hx.reverse hn.reverse (Layout.reverse_roots hp) hb hq hy he h₁ hc.reverse
  rwa [X.reverse_start hx.good,X.reverse_finish hx.good,X.reverse_cost,
    X.reverse_bill hx.good (hx.regular.sub (inside.refl _) sdiff_subset)] at h₂

theorem shifted_rise : ShiftedRise := by
  intro d I J K O _ _ _ _ X G s U P A b m C q x y h hh hx hn hp hb hq hy he hg
  exact ⟨h.forward hh hx hn hp hb hq hy he hg,h.backward hh hx hn hp hb hq hy he hg⟩

end VASS.Ordinary.Travel.Pricing
