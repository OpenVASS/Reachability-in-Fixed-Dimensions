import Proofs.Upper.SiteDivision.Join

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
    {G₀ : Layout O}

theorem site_division : SiteDivision := by
  intro d I J K O _ _ _ X G s U P A b T δ hx hp hc _ hd H hh
  have hu := hp.trans (G.roots_sub s U)
  have h₀ := (hx.toFollows.backs.sub (inside.refl s) hu).division hc
  obtain ⟨H',hh',hs⟩ := hh.tighten hx.toFollows sdiff_subset hd
  have hn := hh'.regular.nest_ordered.nested
  refine ⟨_,h₀.join hh'.nest,Layout.join_nested hp hn,Layout.join_roots hp _,
    Layout.join_left ..,?_⟩
  rw [Layout.join_right,mul_assoc]
  have he : ((U \ P).card:ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have h : 1+2*((U \ P).card:ℝ) ≤ 1+2*(U.card:ℝ) := by linarith only [he]
  exact (hh'.regular.nest_sum hx.good).trans <|
    mul_le_mul h hs hh'.regular.sum_nonneg (by positivity)

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Runs.below (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U) (hc : G.calm s U X.rate T)
    (hv : G.calm s P X.rate δ) (ht : 0 ≤ T) (hd : 0 < δ) :
    ∃ H, Division X G H s U δ ∧ H.Nested s U ∧ P ⊆ H.roots s U ∧
      X.bill H s U A.precision ≤ (1+2*U.card:ℝ)*(2+T/δ)*X.bill G s U A.precision := by
  have hu := hp.trans (G.roots_sub s U)
  have h := (hx.toFollows.backs.division hc).sub (inside.refl s) (sdiff_subset (t:=P))
  obtain ⟨H,hh,hn,hu',he,hs⟩ := site_division X G s U P A b T δ hx hp hv ht hd G h
  refine ⟨H,hh,hn,hu',?_⟩
  have h₀ : (1:ℝ) ≤ (1+2*U.card:ℝ)*(2+T/δ) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (by linarith only [div_nonneg ht hd.le])
  rw [Track.bill,Track.bill,← H.add_sum s hu,← G.add_sum s hu,he,mul_add,
    mul_add _ (G.sum s (U \ P))]
  exact add_le_add (le_mul_of_one_le_left (hx.load_nonneg _) h₀)
    (add_le_add hs (le_mul_of_one_le_left (hx.regular.sub (inside.refl s) hu).sum_nonneg h₀))

end VASS.Ordinary.Travel.Pricing
