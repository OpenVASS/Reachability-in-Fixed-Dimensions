import Proofs.Upper.EditPrices.Terms

/-! Stock changes stay on the free sites. Thus a change in price
can only occur across a position with zero outgoing stock there. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Linear.Edit Finset Matrix Shorten
open scoped Classical

namespace Edits

variable {I J U : Type} {d k h t L M C R r E n : ℕ} {T : ℕ → Finset I}
    {A : Lot d I J} {G : U → Lot d I J} {p : ℕ → I → ℝ} {z : J → ℝ}
    {x : U → ℝ} {i : I} {j : J} {u : U} {c : ℝ}

abbrev items (G : U → Lot d I J) (u : U) := (G u).item

def date (G : U → Lot d I J) (u : U) := (G u).item.time

variable [Fintype U]

noncomputable def account (G : U → Lot d I J) (p : ℕ → I → ℝ) (z : J → ℝ)
    (x : U → ℝ) : Account (I ⊕ J) :=
  ⟨fun t => Sum.elim (Edit.left (items G) x t) 0,
   fun t => Sum.elim (Edit.right (items G) x t) 0,fun t => Sum.elim (p t) z⟩

theorem ordered_account (hg : ∀ u, (G u).Valid h k L M T)
    (hp : Monotone p) (z : J → ℝ) (hx : 0 ≤ x) : (account G p z x).Ordered h := by
  constructor
  · intro t _ j
    rcases j with i|j
    · refine sum_nonneg fun u _ => ?_
      split
      · exact mul_nonneg (hx _) ((hg u).left i)
      exact le_rfl
    exact le_rfl
  · intro t _ j
    rcases j with i|j
    · refine sum_nonneg fun u _ => ?_
      split
      · exact mul_nonneg (hx _) ((hg u).right i)
      exact le_rfl
    exact le_rfl
  intro t _ i
  rcases i with i|j
  · exact hp (Nat.le_succ _) _
  exact le_rfl

theorem capped_account (p : ℕ → I → ℝ) (z : J → ℝ)
    (hc : 0 ≤ c) (hy : Edit.Capped h (items G) x c) :
    (account G p z x).Capped h (fun _ => c) := by
  intro t ht
  constructor
  · rintro (i|j)
    · exact (hy t ht i).1
    exact hc
  rintro (i|j)
  · exact (hy t ht i).2
  exact hc

theorem zero_on_jump (hg : ∀ u, (G u).Valid h k L M T)
    (ho : ∀ t < h, ∀ i ∈ T t, p t i = p (t+1) i)
    (ht : t < h) (he : p t i ≠ p (t+1) i) (x : U → ℝ) :
    Edit.right (items G) x t i = 0 := by
  refine sum_eq_zero fun u _ => ?_
  split
  · next hu =>
    have hs : i ∉ T (G u).item.time := fun hi => he (ho t ht i (hu ▸ hi))
    exact mul_eq_zero_of_right _ ((hg u).free i hs).2
  rfl

theorem seam_eq (hg : ∀ u, (G u).Valid h k L M T) (hp : Monotone p)
    (ho : ∀ t < h, ∀ i ∈ T t, p t i = p (t+1) i) (z : J → ℝ) (hx : 0 ≤ x)
    (ht : t+1 < h) (i : I) :
    (account G p z x).seam t (.inl i) = |Edit.seam (items G) x (t+1) i| := by
  have hl : 0 ≤ Edit.left (items G) x (t+1) i := (ordered_account hg hp z hx).left _ ht (.inl i)
  simp only [Account.seam,account,Sum.elim_inl,Edit.seam,Nat.succ_ne_zero,if_false,
    Nat.add_sub_cancel]
  split
  · exact abs_sub_comm ..
  · next he =>
    rw [zero_on_jump hg ho (Nat.lt_of_succ_lt ht) he,zero_add,sub_zero,abs_of_nonneg hl]

theorem seam_le (hg : ∀ u, (G u).Valid h k L M T) (hp : Monotone p)
    (ho : ∀ t < h, ∀ i ∈ T t, p t i = p (t+1) i) (z : J → ℝ) (hx : 0 ≤ x) (i : I) :
    ∑ t ∈ range (h-1), (account G p z x).seam t (.inl i) ≤
      ∑ t ∈ range (h+1), |Edit.seam (items G) x t i| := by
  rw [sum_range_succ']
  refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le h 1))
    (fun _ _ _ => abs_nonneg _))
  refine sum_le_sum fun t ht => (seam_eq hg hp ho z hx ?_ i).le
  have := mem_range.mp ht
  omega

end Edits

end VASS.Ordinary.Travel.Pricing
