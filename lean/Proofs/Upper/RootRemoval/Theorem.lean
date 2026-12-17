import Proofs.Upper.RootRemoval.Constant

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

theorem stock_le_of_lower (h : 0 ≤ w) (hc : ∀ i ∈ P, c ≤ y i) :
    c * stock P w ≤ pairing P y w := by
  rw [stock,mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hc i hi) (h i)

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Activation.remove_first
    (ha : Activation X G s U (U \ P) (fun _ => P) c δ) (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ) (he : ∀ i ∈ P, |(X s.lo).price i| ≤ ρ) (E : ℕ) :
    (X.suppress (fun _ => P) c).cost s - X.cost s ≤
      2*ρ*G.sum s P + δ*X.load s E := by
  have h := ha.cost hx hd E
  rw [ha.ends hx.toFollows hx.good hp (fun _ _ => Subset.rfl),Track.deduction_pair,
    Track.deduction_pair] at h
  have h₁ := (pairing_le_stock (hx.valid _ hx.good.lo_mem).left
    (fun i hi => (abs_le.mp (he i hi)).2)).trans (mul_le_mul_of_nonneg_left (hx.first hp) hr)
  have h₂ (i) (hi : i ∈ P) : -ρ ≤ (X s.last).price i :=
    (abs_le.mp (he i hi)).1.trans (hx.toFollows.root_le (hp hi) hx.good.lo_mem
      hx.good.last_mem (mem_times.mp hx.good.last_mem).1)
  have h₃ := (mul_le_mul_of_nonpos_left (hx.last hp) (neg_nonpos.mpr hr)).trans
    (stock_le_of_lower (hx.valid _ hx.good.last_mem).right h₂)
  linarith only [(abs_le.mp h).1,h₁,h₃]

theorem root_removal : RootRemoval := by
  intro d I J K O _ _ _ _ X G s U P A b δ ρ t hx hp hd hr ht hc he
  obtain ⟨z,hz,hq,hb⟩ := he.centre hp ht hc
  let Y := X.shift z
  have hy := hx.shift hz
  have ha : Activation Y G s U (U \ P) (fun _ => P) 0 (δ + ρ) := Activation.constant hb
  have hd' := add_nonneg hd hr
  refine ⟨Y.suppress (fun _ => P) 0,ha.runs hy hd',fun _ => Y.load_suppress ..,?_,
    ha.charge hy hd' A.precision,?_,?_,?_,?_⟩
  · intro H hh T
    rw [Track.calm_suppress]
    have hf := (hz.1.sub (inside.refl s) (sdiff_subset (t:=P))).refines hh
    exact ⟨fun h => h.unshift hf,fun h => h.shift hf⟩
  · rintro rfl
    exact ha.remove_first hy hp hd' hr hq A.precision
  · intro hf
    have h : G.fixed s P (fun t => (Y t).price) :=
      hf.plus (hz.1.sub (inside.refl s) (hp.trans (G.roots_sub s U)))
    change |Y.cost s - (Y.suppress (fun _ => P) 0).cost s| ≤ ρ * Y.net G s P
    rw [Track.cost_suppress]
    exact Y.constant_exchange hx.good hp h ht hq
  · intro a i hi
    simp [Track.suppress,Moment.drop,hi,Y,Track.shift,Moment.shift,Moment.move]
  intro E
  have h₀ : (Y.suppress (fun _ => P) 0).discrepancy s (U \ P) = X.discrepancy s (U \ P) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun a _ => ?_
    simp only [Track.suppress,Moment.fault_drop,if_neg (mem_sdiff.mp hi).2]
    rfl
  rw [Track.bill,Track.load_eq (ha.runs hy hd').toFollows,h₀,Track.charge,
    Finset.sdiff_sdiff_eq_self (hp.trans (G.roots_sub s U))]
  rfl

end VASS.Ordinary.Travel.Pricing
