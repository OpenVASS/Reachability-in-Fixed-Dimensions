import Proofs.Upper.EditPrices.Accounts

/-! A single account with the observation sites held at constant prices. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Linear.Edit Finset Matrix Shorten
open scoped Classical

namespace Edits

variable {I J U : Type} {d k h t L M C R r E n : ℕ} {T : ℕ → Finset I}
    {A : Lot d I J} {G : U → Lot d I J} {p : ℕ → I → ℝ} {z : J → ℝ}
    {x : U → ℝ} {i : I} {j : J} {u : U} {c : ℝ}

variable [Fintype I] [Fintype J] [Fintype U]

noncomputable def common (I J : Type) [Fintype J] : Finset (I ⊕ J) := univ.image Sum.inr

theorem other : univ \ common I J = (univ.image Sum.inl : Finset (I ⊕ J)) := by
  ext a
  cases a <;> simp [common]

noncomputable abbrev terms (G : U → Lot d I J) (p : ℕ → I → ℝ) (z : J → ℝ) :=
  fun u => (G u).term p z

theorem dates (hh : 0 < h) (hg : ∀ u, (G u).Valid h k L M T) (hp : Monotone p)
    (hx : 0 ≤ x) (hr : ∀ u, (G u).Resists (power C M) p z) :
    Dated (account G p z x) h (date G) (terms G p z) x
      (Data.initial k (Fintype.card I + Fintype.card J) L C (2*C) M) 1 := by
  refine ⟨hh,ordered_account hg hp z hx,?_,le_rfl,zero_le_one,hx,fun u => .inl (hg u).time,
    fun u => (hg u).ready,fun u => (hg u).limited,fun u => (hg u).guards,fun u => (hg u).small,
    fun _ _ => rfl,fun u _ => Lot.ready (hg u) (hr u)⟩
  rw [Fintype.card_sum]
  exact Nat.lt_succ_self _

theorem balance (hg : ∀ u, (G u).Valid h k L M T) (p : ℕ → I → ℝ) (z : J → ℝ)
    (x : U → ℝ) :
    Pricing.Balanced (account G p z x) h (date G) (terms G p z) x (univ \ common I J) := by
  rw [other]
  intro t _ a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  simp only [account,Sum.elim_inl,Edit.left,Edit.right,items,date,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  split
  · rw [(hg u).stock,mul_add]
    rfl
  simp

omit [Fintype I] in
theorem constant (G : U → Lot d I J) (p : ℕ → I → ℝ) (z : J → ℝ)
    (x : U → ℝ) (a : I ⊕ J) (ha : a ∈ common I J) (t : ℕ) :
    (account G p z x).rate t a = (account G p z x).rate (t+1) a := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  rfl

theorem cost (hg : ∀ u, (G u).Valid h k L M T) (p : ℕ → I → ℝ) (z : J → ℝ) (x : U → ℝ) :
    -(x ⬝ᵥ costs (terms G p z)) = ∑ u, x u * (items G u).length := by
  rw [dotProduct,← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  change -(x u * ((G u).term p z).gain 1 (G u).query.word) = x u * (G u).item.length
  rw [Lot.cost,(hg u).length,mul_neg,neg_neg]

theorem length (hg : ∀ u, (G u).Valid h k L M T) (p : ℕ → I → ℝ) (z : J → ℝ) (x : U → ℝ) :
    x ⬝ᵥ lengths (terms G p z) = ∑ u, x u * (items G u).length :=
  sum_congr rfl fun u _ => congrArg (x u * ·) (hg u).length.symm

theorem observed (hg : ∀ u, (G u).Valid h k L M T) (p : ℕ → I → ℝ) (z : J → ℝ) (x : U → ℝ) :
    (∑ a ∈ common I J, |∑ u, x u * changeOf (terms G p z u) a|) =
      ∑ j, |Edit.net (items G) x j| := by
  rw [common,sum_image Sum.inr_injective.injOn]
  exact sum_congr rfl fun j _ => congrArg abs
    (sum_congr rfl fun u _ => congrArg (x u * ·) ((hg u).obs j).symm)

theorem stock_cost (hg : ∀ u, (G u).Valid h k L M T) (hp : Monotone p)
    (ho : ∀ t < h, ∀ i ∈ T t, p t i = p (t+1) i) (z : J → ℝ) (hx : 0 ≤ x) :
    (∑ a ∈ univ \ common I J, ∑ t ∈ range (h-1), (account G p z x).seam t a) ≤
      ∑ i, ∑ t ∈ range (h+1), |Edit.seam (items G) x t i| := by
  rw [other,sum_image Sum.inl_injective.injOn]
  exact sum_le_sum fun i _ => seam_le hg hp ho z hx i

end Edits

end VASS.Ordinary.Travel.Pricing
