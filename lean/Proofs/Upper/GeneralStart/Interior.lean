import Proofs.Upper.GeneralStart.Pair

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

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem Margin.interior (h : Margin A m C B L₀) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hs : Loss.steps A.width ≤ n) (hi : Through d I J K O A C (U.card-1))
    (hh : HighBelow d I J K O A m C U.card)
    (hl : LowerRank d I J K O A m C U.card k₀ n) (hd : LowerDepth d I J K O A C U.card k₀ (U \ P).card)
    (hx : Runs X G s U A 1) (hn : G.Nested s U)
    (hp : P ⊆ G.roots s U) (hne : P.Nonempty) (hk : X.Rank G s U k₀)
    (ht : t ∈ s.times) (hy : ∀ i ∈ P, |(X t).price i| ≤ 1) :
    Control X G s U A.precision (L₀^12) := by
  have ht' := mem_times.mp ht
  have he : 2 ≤ L₀^6 := by
    linarith only [h.base,h.c_le,h.lpow (by decide : 1 ≤ 6)]
  let u : Span := ⟨t,s.hi⟩
  have hu : u.inside s := ⟨ht'.1,le_rfl⟩
  have hu' := h.bounded hrd hs hi hh hl hd (hx.sub hu ht'.2) (hn.sub hu Subset.rfl)
    (hp.trans (Layout.roots_inside hu)) hne (hk.sub hu)
    (fun i h' => (abs_le.mp (hy i h')).1)
  rcases ht'.1.eq_or_lt with h₀|h₀
  · rw [show u = s from Span.ext h₀.symm rfl] at hu'
    exact hu'.weak hx (by linarith only [he]) (pow_le_pow_right₀ h.lone (by decide))
  let r : Span := ⟨s.lo,t⟩
  have hr : r.inside s := ⟨le_rfl,ht'.2.le⟩
  have hg : r.good := h₀
  have ha : (X.reverse r).above r P (-1) := by
    intro i hi'
    change -1 ≤ -(X (r.back r.lo)).price i
    rw [hg.back_lo,neg_le_neg_iff]
    have ht₁ := hx.toFollows.root_le (hp hi') (hr.times hg.last_mem) ht
      (show r.last ≤ t from Nat.sub_le t 1)
    exact ht₁.trans (abs_le.mp (hy i hi')).2
  have h₁ := h.bounded hrd hs hi hh hl hd (hx.sub hr hg).reverse
    (hn.sub hr Subset.rfl).reverse (Layout.reverse_roots (hp.trans (Layout.roots_inside hr)))
    hne (hk.sub hr).reverse ha
  rw [show L₀^12 = (L₀^6)^2 by ring]
  exact Control.join hx he h₀ ht'.2 (h₁.unreverse (hx.sub hr hg)) hu'

theorem Margin.centered (h : Margin A m C B L₀) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hs : Loss.steps A.width ≤ n) (hi : Through d I J K O A C (U.card-1))
    (hh : HighBelow d I J K O A m C U.card)
    (hl : LowerRank d I J K O A m C U.card k₀ n) (hd : LowerDepth d I J K O A C U.card k₀ (U \ P).card)
    (hx : Runs X G s U A 1) (hn : G.Nested s U)
    (hp : P ⊆ G.roots s U) (hne : P.Nonempty) (hk : X.Rank G s U k₀)
    (ht : t ∈ s.times) (hy : Close X G s U P t x) (he : 1 ≤ x) :
    -X.cost s ≤ x*L₀^12*X.bill G s U A.precision ∧
    ∃ H, Division X G H s U x ∧ H.sum s U ≤
      L₀^12*(L₀^12*X.bill G s U A.precision + max (X.cost s) 0/x) := by
  obtain ⟨z,hz,hz'⟩ := hy
  let Y := X.shift (-z)
  have hx' := zero_lt_one.trans_le he
  have hl' := h.lpos
  have hy' : Runs (Y.scale x⁻¹) G s U A 1 :=
    ((hx.shift hz.neg).scale (inv_nonneg.mpr hx'.le)).weaken
      (by rw [mul_one]; exact inv_le_one_of_one_le₀ he)
  have hprice (i) (hi' : i ∈ P) : |(Y.scale x⁻¹ t).price i| ≤ 1 := by
    change |x⁻¹ * ((X t).price i - z t i)| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr hx'),inv_mul_eq_div,div_le_one hx']
    exact hz' i hi'
  have h₁ := h.interior hrd hs hi hh hl hd hy' hn hp hne hk ht hprice
  obtain ⟨h₂,H,hh',hb⟩ := h₁.unscale (by positivity) hx'
  exact ⟨h₂,H,hh'.unshift hz.neg.1,hb⟩

end VASS.Ordinary.Travel.Pricing
