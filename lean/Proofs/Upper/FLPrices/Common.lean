import Proofs.Upper.FLPrices.Plan
import Proofs.Upper.FLPrices.Precision
import Proofs.Upper.FLPrices.Scaled
import Proofs.Upper.FLPrices.Jump

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.PriceRecords

open Finset Linear Linear.Ordered Linear.Ledger Linear.Selection Travel Travel.Pricing
open scoped Classical

def meshDen (d L : ℕ) := 2*(d+1)*((d+1)*L)+1

def peakCoeff (d L A C : ℕ) :=
  3*C^4*((1+C^4)*(d+1+2*meshDen d L)+(1+4*d*A))

variable {d n L A C E M a b : ℕ} {J K : Type} [Fintype J] [Fintype K]
    {r : PriceRecords d (d+1) n J K} {X : Scaling n}
    {W : Stretches d} {D : Finset (Fin d)} {offset : Fin d → ℝ}
    {I : Finset ℕ} {U V Γ : ℝ} {p : ℕ → Fin d → ℝ}

/-- FL (4) on the physical timeline, with the price coefficient
chosen independently of the word size and precision. -/
theorem common_peaks (hh : ArbitraryHigh)
    (hplan : PricePlan (d+1) (d+1) d (Fintype.card J) L C)
    (h : r.Prepared (Data.initial (d+1) d L C E M)) (hE : 1 ≤ E)
    (hlen : (∑ k, r.multiplicity k * (r.query k).word.length) ≤ E*W.scale)
    (g : Geometry W A offset) (hav : Available W D a b) (hn : W.cuts W.count ≤ n)
    (hne : I.Nonempty) (hI : I ⊆ Ico a b)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hp : X.Placement W D a b U) (he : X.endpointFee D W.stock ≤ V)
    (hs : r.scale = X.weight) (hd : r.sites = D) (hw : r.stock = W.stock)
    (hm : Monotone p) (hr : Monotone r.price)
    (hinc : ∀ t ∈ range (n-1), X.shared t → ∀ i ∈ D,
      r.price (t+1) i - r.price t i ≤ p (t+1) i - p t i)
    (hold : (∑ t ∈ range (n-1), ∑ i ∈ W.tests,
      (p (t+1) i - p t i) * W.stock (t+1) i) ≤ Γ) (hΓ : Γ ≤ W.scale)
    (hCost : (∑ t ∈ range n, X.weight t * r.costAt t) ≤ ((1+4*d*A : ℕ) : ℝ))
    (hSep : ∀ i ∈ W.basis, ∀ u ∈ I, ∀ v ∈ I, u+3 ≤ v →
      4 ≤ r.price (W.peaks v) i - r.price (W.peaks u) i) :
    (∑ i ∈ I, X.weight (W.peaks i) * W.heights i) ≤ (peakCoeff d L A C : ℝ)*(1+U+V) := by
  let J₀ : ℝ := meshDen d L
  have hj : 1 ≤ J₀ := by
    unfold J₀ meshDen
    exact_mod_cast Nat.le_add_left 1 _
  have hj' : 0 < J₀ := zero_lt_one.trans_le hj
  have hθ : 0 < 1/J₀ := one_div_pos.mpr hj'
  have hmesh : 1/J₀ ≤ 1 := (div_le_iff₀ hj').mpr (by simpa only [one_mul] using hj)
  have hbudget : 1/2+((Data.initial (d+1) d L C E M).expense:ℝ)*(1/J₀) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, ← le_sub_iff_add_le', div_le_iff₀ hj']
    unfold J₀ meshDen Data.expense Data.initial
    push_cast
    linarith
  have hjump := (hp.jump_bound g hav hm hinc hold).trans
    (show Γ / W.scale ≤ 1/J₀*J₀ by
      rw [div_mul_cancel₀ _ hj'.ne']
      exact (div_le_iff₀ g.positive).mpr (by simpa using hΓ))
  have hload := length_budget g.positive (r := r)
    (fun t _ => by rw [hs]; exact (hp.weight_le g.positive).2) h.weights hE hlen
  rw [hs] at hload
  have hb := scaled_peaks (L := (C:ℝ)^4) h g hav hn hne hI hU hV hp he hs hd hw
    (fun _ _ hle => hr hle) hθ hmesh hbudget (by positivity) hj'.le
    (Nat.cast_nonneg (1+4*d*A)) hload hjump hCost hSep (plan_prices hh hplan hE M)
  unfold peakCoeff
  unfold J₀ at hb
  push_cast at hb ⊢
  exact hb

end VASS.Ordinary.Raw.Terminal.Redemption.FL.PriceRecords
