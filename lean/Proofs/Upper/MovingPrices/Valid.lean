import Proofs.Upper.MovingPrices.Term

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k l u : ℕ} {I J K O : Type}
  {A : Data} {m m' : Moment d I J K O}
  {z q : O → ℝ} {V : K → Frame I} {s : Finset O} {t : Term d I J} {T : O → I → ℤ}
  {b r f θ : ℝ} {i : O} {w : List (Arc d)}

namespace Moment

variable [Fintype I] [Fintype O]

theorem Valid.weaken (h : m.Valid A b) (he : b ≤ r) : m.Valid A r :=
  {h with ready := fun a => (h.ready a).weaken he}

theorem Valid.shift (h : m.Valid A b) (hz : m.permits z) : (m.shift z).Valid A b := by
  refine {h with prices := ?_}
  intro a i
  change evaluate _ (m.term a).price = evaluate _ (m.price + z)
  erw [evaluate_add,hz a i,add_zero]
  exact h.prices a i

theorem Valid.refine (h : m.Valid A b) (hv : ∀ a, (V a).Valid B)
    (hs : ∀ a, (V a).smaller (m.frame a)) :
    (m.refine V).Valid {A with space := B} b :=
  {h with spaces := hv, prices := fun a => (h.prices a).smaller (h.spaces a) (hs a)}

theorem Valid.move (h : m.Valid A b) (hr : 0 ≤ r) (hz : ∀ i, |z i| ≤ r) :
    (m.move z).Valid A (b + A.expense*r) := by
  refine {h with ready := fun a => (h.ready a).move h.terms h.sites (h.copy a) hr hz, prices := ?_}
  intro a i
  change evaluate ((m.frame a).gen i) ((m.term a).price + pull (m.copy a) z) =
    evaluate (applyInt (m.copy a) ((m.frame a).gen i)) (m.price+z)
  rw [evaluate_add,evaluate_add,pull_apply,h.prices a i]

theorem Valid.scale (h : m.Valid A b) (hr : 0 ≤ r) :
    (m.scale r).Valid A (r*b) := by
  refine {h with ready := fun a => (h.ready a).scale hr, prices := ?_}
  intro a i
  simp only [Moment.scale,evaluate_smul,h.prices a i]

theorem Valid.reverse (h : m.Valid A b) : m.reverse.Valid A b := by
  refine {h with left := h.right,right := h.left, copy := fun a i j => by simpa [Moment.reverse] using h.copy a i j,prices := ?_}
  intro a i
  simp only [Moment.reverse,Pi.neg_apply,h.prices a i]
  simp [applyInt,dot,evaluate]

theorem Valid.drop [DecidableEq O] (h : m.Valid A b) (hz : ∀ i ∈ s, m.price i = 0)
    (z : O → ℝ) : (m.drop s z).Valid A b := by
  refine {h with left := ?_,right := ?_,copy := ?_,prices := ?_}
  · intro i
    change 0 ≤ if i ∈ s then 0 else m.input i
    split
    · exact le_rfl
    · exact h.left i
  · intro i
    change 0 ≤ if i ∈ s then 0 else m.output i
    split
    · exact le_rfl
    · exact h.right i
  · intro a i j
    by_cases hi : i ∈ s
    · simp [Moment.drop,hi]
    · simpa [Moment.drop,hi] using h.copy a i j
  · intro a j
    simp only [Moment.drop,h.prices a j]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp [hi,hz i hi,applyInt,dot]
    · simp [hi,applyInt]

end Moment

end VASS.Ordinary.Travel.Pricing
