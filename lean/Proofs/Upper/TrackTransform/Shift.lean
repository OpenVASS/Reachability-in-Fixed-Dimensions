import Statements.TrackTransform
import Proofs.Upper.RootStock.Theorem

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

theorem Layout.fixed.refines (h : G.fixed s U z) (hh : H.Refines G s U) :
    H.fixed s U z := fun i hi t ht hn => h i hi t ht (fun he => hn (hh i hi t ht he))

theorem Layout.calm.mono (hc : G.calm s U X.rate δ) (h : δ ≤ θ) :
    G.calm s U X.rate θ := fun _ hi _ ha _ ht he => (hc _ hi _ ha _ ht he).trans h

theorem Layout.calm.shift (hc : G.calm s U X.rate δ) (hz : G.fixed s U z) :
    G.calm s U (X.shift z).rate δ := by
  intro i hi a ha t ht he
  change (X a).price i + z a i - ((X t).price i + z t i) ≤ δ
  rw [hz.eq hi ha ht he,add_sub_add_right_eq_sub]
  exact hc i hi a ha t ht he

theorem Layout.calm.unshift (hc : G.calm s U (X.shift z).rate δ) (hz : G.fixed s U z) :
    G.calm s U X.rate δ := by
  intro i hi a ha t ht he
  have h := hc i hi a ha t ht he
  change (X a).price i + z a i - ((X t).price i + z t i) ≤ δ at h
  rw [hz.eq hi ha ht he,add_sub_add_right_eq_sub] at h
  exact h

theorem Layout.calm.scale (hc : G.calm s U X.rate δ) (hp : 0 ≤ c) :
    G.calm s U (X.scale c).rate (c*δ) := by
  intro i hi a ha t ht he
  change c * X.rate i a - c * X.rate i t ≤ c*δ
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (hc i hi a ha t ht he) hp

theorem Layout.calm.unscale (hc : G.calm s U (X.scale c).rate δ) (hp : 0 < c)
    (h : δ ≤ c*θ) : G.calm s U X.rate θ := by
  intro i hi a ha t ht he
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub]
  exact (hc i hi a ha t ht he).trans h

variable [Fintype I] [Fintype O]

theorem Runs.shift (hx : Runs X G s U A b) (hz : Admissible X G s U z) : Runs (X.shift z) G s U A b := by
  refine ⟨⟨hx.regular,hx.live,?_,hx.left,hx.right⟩,hx.good,hx.width,
    fun _ ht => (hx.valid _ ht).shift (hz.2 _ ht)⟩
  intro i hi t ht hn
  obtain ⟨h,h',he⟩ := hx.joins i hi t ht hn
  have hc := hz.1 i hi t ht hn
  exact ⟨add_le_add h hc.le,h',fun hne => he (fun eq => hne (congrArg₂ (· + ·) eq hc))⟩

theorem Runs.scale (hx : Runs X G s U A b) (hp : 0 ≤ c) : Runs (X.scale c) G s U A (c*b) := by
  refine ⟨⟨hx.regular,hx.live,?_,hx.left,hx.right⟩,hx.good,hx.width,
    fun _ ht => (hx.valid _ ht).scale hp⟩
  intro i hi t ht hn
  obtain ⟨h,h',he⟩ := hx.joins i hi t ht hn
  exact ⟨mul_le_mul_of_nonneg_left h hp,h',fun hne => he (fun eq => hne (congrArg (c*·) eq))⟩

theorem Track.rank_shift (X : Track d I J K O) (z : ℕ → O → ℝ) (G : Layout O) (s : Span)
    (U P : Finset O) (t : ℕ) : (X.shift z).rank G s U P t = X.rank G s U P t := rfl

theorem Track.rank_scale (X : Track d I J K O) (c : ℝ) (G : Layout O) (s : Span)
    (U P : Finset O) (t : ℕ) : (X.scale c).rank G s U P t = X.rank G s U P t := rfl

omit [Fintype O] in
theorem Track.cost_scale [Fintype K] (X : Track d I J K O) (c : ℝ) (s : Span) :
    (X.scale c).cost s = c * X.cost s := by
  simp only [cost,scale,total,Moment.cost_scale,mul_sum]

end VASS.Ordinary.Travel.Pricing
