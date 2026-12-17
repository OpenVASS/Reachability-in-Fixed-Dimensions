import Statements.BandRequest
import Proofs.Upper.PositionFlow.Theorem

/-! Absorb one possibly short position per original return and all
omitted extra columns into the size cutoff for the band. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit Shorten
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}
    {F : Shorten.Slot d I} {v : List (Arc d)} {g : Arc d → ℤ}
    {x : Row d}
    {s l u o α β : ℕ}

theorem Band.Sized.budget (he : E.Sized d) : E.length ≤ E.budget :=
  Nat.le_mul_of_pos_right _ he.edge

theorem Band.Sized.block (he : E.Sized d) : 1 ≤ E.block := by
  by_contra! h
  have := he.pos
  simp [Band.length,show E.block = 0 by omega] at this

theorem Band.Sized.required (he : E.Sized d) (j : ℕ) :
    E.scale ≤ E.required j ∧ E.scale * E.budget ≤ E.required j ∧
      2 * E.budget ≤ E.required j ∧
      E.scale * (columns j E.edge * (E.requests*E.copies)) ≤ E.required j := by
  unfold Band.required
  have h := Nat.le_mul_of_pos_left (1 + 2*E.budget + columns j E.edge *
    (E.requests*E.copies)) he.scale
  exact ⟨Nat.le_mul_of_pos_right _ (by omega),Nat.mul_le_mul_left _ (by omega),
    by omega,Nat.mul_le_mul_left _ (by omega)⟩

variable [Fintype I] [Fintype K]

theorem original_le (D : K → Shorten.Slot d I) (A : I → U → ℤ)
    (W : Inventory d K U) (V : K → ℕ) :
    1 ≤ original D A W V ∧ Fintype.card K ≤ original D A W V ∧
    (∑ a, V a) ≤ original D A W V ∧ normI (W.obs D A) ≤ original D A W V := by
  simp only [original,peakCharge,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  omega

theorem Table.waste (hc : Table E k h D A W V Y b) :
    E.scale * lostUnits E h W Y b ≤ E.scale * failures E D W +
    2 * W.amount + Fintype.card K * (E.scale * E.length) +
    E.scale * (columns (Fintype.card I) E.edge * (E.requests*E.copies)) := by
  rw [lostUnits,mul_add,mul_sum]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hc.extra.cost)
  refine (sum_le_sum (s := univ) (fun a _ => (hc.chains a).lost (hc.ends a))).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,
    card_univ,smul_eq_mul]
  unfold failures Inventory.amount
  gcongr
  omega

theorem Table.lost (hc : Table E k h D A W V Y b)
    (hf : E.scale * failures E D W ≤ W.amount)
    (hn : E.required (Fintype.card I) * original D A W V < W.amount) :
    E.scale * lostUnits E h W Y b ≤ 5 * W.amount := by
  obtain ⟨ho,hk,-⟩ := original_le D A W V
  obtain ⟨-,hb,-,he⟩ := hc.sized.required (Fintype.card I)
  have h₁ := (he.trans (Nat.le_mul_of_pos_right _ ho)).trans hn.le
  have h₂ : Fintype.card K * (E.scale * E.length) ≤ W.amount := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul ((Nat.mul_le_mul_left _ hc.sized.budget).trans hb) hk).trans hn.le
  exact hc.waste.trans (by omega)

end VASS.Ordinary.Travel.Pricing.Tiles
