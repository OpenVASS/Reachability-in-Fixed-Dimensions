import Proofs.Upper.StockService.Position
import Proofs.Upper.LineStock.Theorem
import Proofs.Upper.FreshSigns.Line

/-! Line selection preserves the full physical vector, including coordinates
outside the test set. The peak threshold can be prescribed arbitrarily. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

theorem saved_service {n : ℕ} (hl : G.length ≤ L) (hv : BoundUpdates G L)
    {f : Fin n → Stock d} {w : Fin n → ℝ} (ho : OfferedList G C a b (List.ofFn f))
    (hs : Saved T x f w N) : Service G C T x a b L h N (List.ofFn f) := by
  have he : Ledger.Preserves (List.ofFn f) (List.ofFn (rescale f w)) := by
    constructor
    · rw [List.sum_ofFn,List.sum_ofFn,hs.total]
    · rw [Ledger.expense,Ledger.expense,List.map_ofFn,List.map_ofFn,
        List.sum_ofFn,List.sum_ofFn]
      exact hs.variation.le
  obtain ⟨t,ht,hn,hp,hx⟩ := place_weights (h := h) hl hv f w ho hs.nonnegative
    ((test_iff _).mpr hs.paid)
  exact ⟨t,ht,hn.trans (charges_bound hs.count),he.trans hp,hx⟩

theorem line_service (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (ho : OfferedList G C a b m) (hp : Ledger.Paid T x m) (hm : ∀ v ∈ m, v ∈ H)
    (hr : rankOn H T ≤ 1) (hs : ∃ z ∈ H, Available T z) :
    Service G C T x a b L h (4*d+2) m := by
  have ht : rankOn H T = 0 ∨ PositiveLine H T := by
    obtain ⟨z,hz,hz'⟩ := hs
    rcases hr.eq_or_lt with e | e
    · exact .inr (positive_line hz hz' e)
    exact .inl (by omega)
  have hu : ∀ i, m.get i ∈ H := fun i => hm _ (List.get_mem m i)
  rw [← List.ofFn_get m] at hp ho ⊢
  obtain ⟨w,hw⟩ := line_stock H T x m.get hu ((test_iff _).mp hp) ht
  exact saved_service hl hv ho hw

end VASS.Ordinary.Raw.Terminal.Outer
