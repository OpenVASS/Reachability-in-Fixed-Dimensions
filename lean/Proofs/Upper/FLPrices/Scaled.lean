import Proofs.Upper.FLPrices.FromRecords
import Proofs.Upper.FLPrices.Budget
import Proofs.Upper.FLScaling.Stretches

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.PriceRecords

open Finset Linear Linear.Ordered Linear.Ledger Linear.Selection Travel Travel.Pricing
open scoped Classical

variable {d dQuery n : ℕ} {J K : Type} [Fintype K]
  {r : PriceRecords d dQuery n J K} {A : Data} {X : Scaling n}
  {W : Stretches d} {D : Finset (Fin d)} {a b B : ℕ} {offset : Fin d → ℝ}
  {I : Finset ℕ} {θ C E L J₀ G₀ : ℝ}

omit [Fintype K] in
theorem endpoint_eq (hs : r.scale = X.weight) :
    FL.endpointFee r.track n X.shared = X.endpointFee r.sites r.stock := by
  simp only [FL.endpointFee, track, stockAt, hs, Scaling.endpointFee, Scaling.boundary,
    Scaling.input, Scaling.output, mass, sum_add_distrib]

theorem scaled_peaks (h : r.Prepared A) (g : Geometry W B offset)
    (hav : Available W D a b) (hn : W.cuts W.count ≤ n)
    (hne : I.Nonempty) (hI : I ⊆ Ico a b)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hp : X.Placement W D a b C) (he : X.endpointFee D W.stock ≤ E)
    (hs : r.scale = X.weight) (hd : r.sites = D) (hw : r.stock = W.stock)
    (hmono : Monotone (fun t : Fin n => r.price t))
    (hθ : 0 < θ) (hmesh : θ ≤ 1) (hbudget : 1/2+(A.expense:ℝ)*θ ≤ 1)
    (hL : 0 ≤ L) (hj : 0 ≤ J₀) (hg : 0 ≤ G₀)
    (hLoad : (∑ t ∈ range n, X.weight t*r.lengthAt t/A.precision) ≤ 1)
    (hJump : (∑ t ∈ range (n-1), if X.shared t then
      ∑ i, (r.price (t+1) i - r.price t i) * X.output D W.stock t i else 0) ≤ θ*J₀)
    (hCost : (∑ t ∈ range n, X.weight t * r.costAt t) ≤ G₀)
    (hSep : ∀ i ∈ W.basis, ∀ u ∈ I, ∀ v ∈ I, u+3 ≤ v →
      4 ≤ r.price (W.peaks v) i - r.price (W.peaks u) i)
    (hPrices : ∀ Y : Pricing.Track dQuery (Fin d) J K (Fin d), ∀ G : Layout (Fin d), ∀ s : Span,
      Runs Y G s univ A 1 → G.Nested s univ →
      max (-Y.cost s) 0 ≤ L*Y.bill G s univ A.precision ∧
      ∃ H, Division Y G H s univ 1 ∧ H.sum s univ ≤
        L*(Y.bill G s univ A.precision+max (Y.cost s) 0)) :
    (∑ i ∈ I, X.weight (W.peaks i) * W.heights i) ≤
      (3*L*((1+L)*((d:ℝ)+1+2*J₀)+G₀))*(1+C+E) := by
  have hi (i) (hi : i ∈ I) : i < W.count := (mem_Ico.mp (hI hi)).2.trans_le hav.ends
  have ht (i) (hi' : i ∈ I) : W.peaks i < n :=
    (g.peak i (hi i hi')).2.1.trans_le ((g.cuts_mono (hi i hi') le_rfl).trans hn)
  obtain ⟨i,hi'⟩ := hne
  have hn' := Nat.zero_lt_of_lt (ht i hi')
  have hin (t) : r.stockAt t t = X.input D W.stock t := by
    funext j
    simp only [stockAt, hs, hd, hw, Scaling.input]
  have hout (t) : r.stockAt t (t+1) = X.output D W.stock t := by
    funext j
    simp only [stockAt, hs, hd, hw, Scaling.output]
  have cap (z : Fin d → ℝ) (hz : 0 ≤ z) (hm : mass univ z ≤ C) : z ≤ fun _ => C :=
    fun j => (single_le_sum (f := z) (fun k _ => hz k) (mem_univ j)).trans hm
  have hmass : (∑ i ∈ I, X.weight (W.peaks i) * W.heights i) =
      ∑ i ∈ I, ∑ j ∈ W.basis, r.stockAt (W.peaks i) (W.peaks i) j := by
    simp_rw [hin]
    exact sum_congr rfl fun i h' => (X.peak_input_mass g hav.retains (hi i h')).symm
  rw [hmass]
  refine peaks_with_uniform_budget (F := 1+E+d*C) hL hj hg hC hE ?_ ?_ le_rfl le_rfl
  · refine peaks (v := fun _ => C) (shared := X.shared) (wherePeak := W.peaks)
      h hn' ?_ (fun _ => hC) ?_ ?_ hmono hθ hmesh hbudget hL ?_ ?_ ?_ ht hSep hPrices
    · rintro t _ ⟨i,hi₁,hi₂,hi₃⟩
      rw [hs, X.weight_eq hi₁ hi₂, X.weight_eq hi₁ hi₃]
    · intro t h'
      apply cap (r.stockAt t t) (valid h h').left
      rw [hin]
      exact (hp.mass_bounds hC t).1
    · intro t h'
      apply cap (r.stockAt t (t+1)) (valid h h').right
      rw [hout]
      exact (hp.mass_bounds hC t).2
    · rw [endpoint_eq hs, hd, hw, hs]
      simpa using add_le_add (add_le_add hLoad he) (le_refl ((d:ℝ)*C))
    · simpa only [hout] using hJump
    · rwa [hs]
  · nlinarith [Nat.cast_nonneg (α := ℝ) d]

end VASS.Ordinary.Raw.Terminal.Redemption.FL.PriceRecords
