import Proofs.Upper.FLPrices.Records
import Proofs.Upper.FLPrices.Prepared

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.PriceRecords

open Finset Travel Travel.Pricing
open scoped Classical

variable {d dQuery n : ℕ} {J K : Type} [Fintype K]
  {r : PriceRecords d dQuery n J K} {shared : ℕ → Prop} {A : Data}
  {v : Fin d → ℝ} {θ C F J₀ G₀ : ℝ} {S : Finset ℕ} {R : Finset (Fin d)}
  {wherePeak : ℕ → ℕ}

theorem peaks (h : r.Prepared A) (hn : 0 < n)
    (hmatch : ∀ t, t+1 < n → shared t → r.scale t = r.scale (t+1))
    (hv : 0 ≤ v) (hleft : ∀ t < n, r.stockAt t t ≤ v)
    (hright : ∀ t < n, r.stockAt t (t+1) ≤ v)
    (hmono : Monotone (fun t : Fin n => r.price t))
    (hθ : 0 < θ) (hmesh : θ ≤ 1) (hbudget : 1/2+(A.expense:ℝ)*θ ≤ 1) (hC : 0 ≤ C)
    (hFixed : (∑ t ∈ range n, r.scale t*r.lengthAt t/A.precision) +
      endpointFee r.track n shared + (∑ i, v i) ≤ F)
    (hJump : (∑ t ∈ range (n-1), if shared t then
      ∑ i, (r.price (t+1) i - r.price t i) * r.stockAt t (t+1) i else 0) ≤ θ*J₀)
    (hCost : (∑ t ∈ range n, r.scale t * r.costAt t) ≤ G₀)
    (hTime : ∀ a ∈ S, wherePeak a < n)
    (hSep : ∀ i ∈ R, ∀ a ∈ S, ∀ b ∈ S, a+3 ≤ b →
      4 ≤ r.price (wherePeak b) i - r.price (wherePeak a) i)
    (hPrices : ∀ Y : Pricing.Track dQuery (Fin d) J K (Fin d), ∀ G : Layout (Fin d), ∀ s : Span,
      Runs Y G s univ A 1 → G.Nested s univ →
      max (-Y.cost s) 0 ≤ C*Y.bill G s univ A.precision ∧
      ∃ H, Division Y G H s univ 1 ∧ H.sum s univ ≤
        C*(Y.bill G s univ A.precision+max (Y.cost s) 0)) :
    (∑ a ∈ S, ∑ i ∈ R, r.stockAt (wherePeak a) (wherePeak a) i) ≤
      3*C*((1+C)*(F+2*J₀)+G₀) := by
  refine prepared_peaks (X := r.track) (shared := shared) (A := A) (b := 1/2)
    (wherePeak := wherePeak) (F := F) (J₀ := J₀) (G₀ := G₀)
    hn (by simpa using h.width) (fun _ ht => valid h ht) ?_ hv hleft hright
    hmono hθ hmesh hbudget hC ?_ hJump ?_ hTime hSep hPrices
  · intro t ht hs
    funext i
    change r.stockAt t (t+1) i = r.stockAt (t+1) (t+1) i
    simp only [stockAt, hmatch t ht hs]
  · have he : (∑ t ∈ range n, (r.track t).load A.precision) =
        ∑ t ∈ range n, r.scale t*r.lengthAt t/A.precision :=
      sum_congr rfl fun t ht => load h (mem_range.mp ht) _
    rwa [he]
  · simpa only [cost h] using hCost

end VASS.Ordinary.Raw.Terminal.Redemption.FL.PriceRecords
