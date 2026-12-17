import Statements.EvenSelection
import Proofs.Upper.BandCost.Theorem
import Proofs.Upper.PriceStep.Theorem

/-! A single call to the smaller price plan and three elementary
enlargements suffice. Only the joint row count enlarges the structural
argument. The final majorant is independent of the actual slot types. -/

namespace VASS.Ordinary.Travel.Pricing

open Bounds Tiles Function Shorten

namespace CI

variable {d k i j c l L C a b x y q : ℕ} {f : ℕ → ℕ}

theorem short_constants : ∃ a, 4 ≤ a ∧
    (∀ q, q*q+q ≤ elementary a q) ∧ (∀ x, 5*x ≤ elementary a x) ∧
    ∀ d i j C L, Covers d i j C L (elementary a (d+i+j+C+L)) := by
  obtain ⟨b,hb⟩ := band_cost
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := ((h.mul h).add h).pair ((Within.const 5).mul h)
  refine ⟨b+c+4,by omega,fun q => (hc q).1.trans (Budget.elementary_index (by omega) _),
    fun x => (hc x).2.trans (Budget.elementary_index (by omega) _),?_⟩
  intro d i j C L
  exact (hb d i j C L).mono (Budget.elementary_index (by omega) _)

theorem short_cover (ha : 4 ≤ a) (hz : ∀ x, 5*x ≤ elementary a x)
    (hb : ∀ d i j C L, Covers d i j C L (elementary a (d+i+j+C+L)))
    (hf : Enough a f) (hd : d ≤ q) (hx : q ≤ x)
    (hi : i+j ≤ elementary a q) (hl : L ≤ x) (hc : C ≤ f (f x)) :
    Covers d i j C (L+1) (f^[elementary a q] x) := by
  have he : 4 ≤ elementary a q := ha.trans ((Nat.le_add_left ..).trans (elementary_ge _ _))
  have hu : x+a ≤ f x := (elementary_ge ..).trans (hf.step x)
  have h₁ := (hi.trans (hf.next hx)).trans (hf.ge _)
  have h₂ := hf.ge (f x)
  have h₃ : d+i+j+C+(L+1) ≤ 5*f (f x) := by omega
  have hn := h₃.trans ((hz _).trans (hf.step _))
  exact (hb d i j C (L+1)).mono ((hf.next hn).trans
    (show f (f (f (f x))) ≤ f^[elementary a q] x from iterate_nat_le hf.ge he x))

theorem more_edge {I : Type} {D : Shorten.Slot d I} (h : D.Bounded k L) :
    D.Bounded k (L+1) :=
  ⟨h.counters,h.length.trans (Nat.le_succ _),
    fun _ he _ => (h.updates _ he _).trans (Nat.le_succ _),
    fun _ _ he => (h.rows _ _ he).trans (Nat.le_succ _)⟩

end CI

end VASS.Ordinary.Travel.Pricing
