import Proofs.Upper.PositionTotals.Local

/-! The total observed by Lemma E is exactly the retained total.
Each lost unit can change each row by at most the original row bound. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}
    {F : Shorten.Slot d I} {v : List (Arc d)} {g : Arc d → ℤ}

variable [Fintype I] [Fintype K]

theorem Table.length (ht : Table E k h D A W V Y b) :
    (∑ u, (items h D Y b u).length) = (volume h Y b : ℝ) := by
  rw [index_sum,volume,Nat.cast_add,Nat.cast_sum]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range,Nat.cast_sum]
    exact sum_congr rfl fun t _ => native_length (((ht.chains a).supply t).valid) a t
  simp [items,lots,columnLot,makeLot]

theorem Table.amount (ht : Table E k h D A W V Y b) :
    volume h Y b + lostUnits E h W Y b = W.amount := by
  rw [volume,lostUnits,Shorten.Inventory.amount,add_add_add_comm,← sum_add_distrib,
    Nat.add_sub_of_le ht.extra.length]
  exact congrArg (· + W.extra.length) (sum_congr rfl fun a _ =>
    (ht.chains a).covered_sum (ht.ends a).le)

theorem Table.net (ht : Table E k h D A W V Y b) (j : I) :
    Linear.Edit.net (items h D Y b) (fun _ => 1) j = (observed h D Y b j : ℝ) := by
  simp only [Linear.Edit.net,one_mul]
  rw [index_sum,observed,Int.cast_add,Int.cast_sum]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range,Int.cast_sum]
    exact sum_congr rfl fun t _ => native_obs (((ht.chains a).supply t).valid) a t j
  rw [total,← get_sum,Int.cast_sum]
  simp [items,lots,columnLot,makeLot,readings]

theorem Table.error (ht : Table E k h D A W V Y b) (j : I) :
    (W.obs D A j - observed h D Y b j).natAbs ≤ E.edge * lostUnits E h W Y b := by
  rw [Shorten.Inventory.obs,observed,lostUnits,add_sub_add_comm,← sum_sub_distrib,
    mul_add,mul_sum]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add
    (Rounding.weighted_bound _ _ (fun a => (ht.chains a).readings (ht.ends a).le j) _)
    (ht.extra.error j))

theorem position_totals : PositionTotals := by
  intro d I K U _ _ E k h D A W V Y b ht
  exact ⟨ht.length,ht.amount,ht.net,ht.error⟩

end VASS.Ordinary.Travel.Pricing.Tiles
