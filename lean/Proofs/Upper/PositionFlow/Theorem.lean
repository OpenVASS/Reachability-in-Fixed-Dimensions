import Proofs.Upper.PositionFlow.Pay

/-! Adding seam discrepancies over all stock coordinates. This
introduces the physical dimension as a factor, irrespective of
the lengths of the native returns. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}
    {F : Shorten.Slot d I} {v : List (Arc d)} {g : Arc d → ℤ}
    {x : Row d}

theorem mismatch (E : Band) (D : K → Shorten.Slot d I) (W : Shorten.Inventory d K U)
    (Y : K → ℕ → Place d) (a : K) (i : Fin d) (h t : ℕ) :
    |(flow E D W Y).mismatch h t (a,i)| =
    ((jump (incoming E (initial (D a)) (W.word a) (Y a) i)
      (outgoing E (initial (D a)) (W.word a) (Y a) i) h t).natAbs : ℝ) := by
  unfold Flow.mismatch jump
  simp only [flow]
  split_ifs <;>
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] <;> simp

variable [Fintype K]

theorem charge_eq (E : Band) (D : K → Shorten.Slot d I) (W : Shorten.Inventory d K U)
    (Y : K → ℕ → Place d) (h : ℕ) :
    (flow E D W Y).charge h =
    ((∑ a, ∑ i, seams (incoming E (initial (D a)) (W.word a) (Y a) i)
      (outgoing E (initial (D a)) (W.word a) (Y a) i) h : ℕ) : ℝ) := by
  simp only [Flow.charge,Fintype.sum_prod_type,mismatch,seams,Nat.cast_sum]

theorem sum_toll (E : Band) (V n a b : K → ℕ) :
    (∑ x, toll E (V x) (n x) (a x) (b x)) =
      toll E (∑ x, V x) (∑ x, n x) (∑ x, a x) (∑ x, b x) := by
  simp only [toll,sum_add_distrib,← mul_sum]

variable [Fintype I]

theorem Table.charge (hc : Table E k h D A W V Y b) :
    E.scale * (flow E D W Y).charge h ≤
      ((d * toll E (∑ a, V a) W.amount (failures E D W) (lostUnits E h W Y b) : ℕ) : ℝ) := by
  rw [charge_eq,← Nat.cast_mul,Nat.cast_le,mul_sum]
  let f := fun a => missed (E.clear (D a).guard) (initial (D a)) (W.word a)
  let u := fun a => unused E h (W.word a) (Y a)
  calc
    _ ≤ ∑ a, d * toll E (V a) (W.word a).length (f a) (u a) := by
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      exact (sum_le_sum (s := univ) fun i _ =>
        (hc.chains a).seam_bound (hc.ends a) i).trans (by simp [f,u])
    _ ≤ _ := by
      rw [← mul_sum,sum_toll]
      unfold toll Shorten.Inventory.amount lostUnits failures
      dsimp only [u,f]
      gcongr <;> omega

theorem position_flow : PositionFlow := by
  intro d I K U _ _ E k h D A W V Y b hc
  exact ⟨hc.fits,hc.charge⟩

end VASS.Ordinary.Travel.Pricing.Tiles
