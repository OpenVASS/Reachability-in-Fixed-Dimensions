import Proofs.Upper.DatedPrices.Sum

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Finset Matrix Span Shorten
open scoped Classical

variable {d h t a n E M L p k j R : ℕ} {I J K : Type} {A : Data} {b m : ℝ}
    {T : K → Term d I J} {F W : Account I} {date : K → ℕ} {x : K → ℝ}
    {y : I → ℝ} {U V P : Finset I} {i : I} {u : K}

namespace Dated

variable [Fintype I] [Fintype K] [DecidableEq I]

theorem initial (hf : Dated F h date T x A b) (hw : W.Joined F h) (hy : F.Capped h y)
    (he : Balanced F h date T x univ) (E : ℕ) :
    (track W date T x).initial (layout y) (span h) univ univ E ≤
      (∑ i, F.input 0 i) + F.charge h + (x ⬝ᵥ lengths T) / E := by
  have hx := hf.runs hw hy
  have hs : (track W date T x).start (span h) univ = ∑ i, F.input 0 i := by
    change (∑ i, W.input 0 i) = _
    rw [hw.first]
  have hd := discrepancy hw he
  rw [sum_comm (s:=univ) (t:=range (h-1))] at hd
  rw [Track.initial,hs,Track.bill,Track.load_eq hx.toFollows,hf.measure,Finset.sdiff_self,
    Layout.sum,Finset.sum_empty,add_zero]
  unfold Account.charge
  linarith only [hd]

variable [Fintype J]

theorem high (hf : Dated F h date T x A b) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (Common.rounds A.width) A)
    (hb : b ≤ m) (he : Balanced F h date T x univ) (hp : ∀ i, 1 ≤ F.rate 0 i) :
    -(x ⬝ᵥ costs T) ≤ Joint.bound m A.width *
      ((∑ i, F.input 0 i) + F.charge h + (x ⬝ᵥ lengths T) / A.precision) := by
  have hr := hrd.take (Nat.le_add_right (Joint.rounds A.width) (A.width+1))
  obtain ⟨W,hw⟩ := account_seams F h hf.time hf.order
  obtain ⟨y,hy⟩ := capped hf.order
  have hx := hf.runs hw hy
  have ha : (track W date T x).above (span h) univ 1 := by
    intro i _
    change 1 ≤ W.rate 0 i
    rw [hw.same]
    exact hp i
  have hl := (joint_prices (K:=K) (O:=I) A m hr).2 (Nat.lt_succ_of_le hx.card.le)
    (hx.weaken hb) (nested h y) (roots h y univ) ha
  rw [hf.cost] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (hf.initial hw hy he _) (Joint.limits hr).pos.le)

end Dated

end VASS.Ordinary.Travel.Pricing
