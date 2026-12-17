import Proofs.Upper.BandRequest.Numbers

/-! Invoke WA Lemma E at the smaller guard count. The width and
per-letter bounds are fixed before choosing the band. -/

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

variable [Fintype I] [Fintype K]

theorem Table.norm (hc : Table E k h D A W V Y b) :
    (∑ j, |Linear.Edit.net (Tiles.items h D Y b) (fun _ => 1) j|) ≤
      ((normI (W.obs D A) + Fintype.card I * (E.edge*lostUnits E h W Y b) : ℕ) : ℝ) := by
  simp only [hc.net,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,← Nat.cast_sum,
    Nat.cast_le]
  have he : ∀ j, (observed h D Y b j).natAbs ≤ (W.obs D A j).natAbs +
      E.edge * lostUnits E h W Y b := fun j => by
    have := hc.error j
    omega
  exact (sum_le_sum (s := univ) fun j _ => he j).trans (by simp [normI,sum_add_distrib])

theorem Table.paid (hc : Table E k h D A W V Y b)
    (hp : E.Priced d (Fintype.card (K × Fin d)) (Fintype.card I) C)
    (hf : E.scale * failures E D W ≤ W.amount)
    (hn : E.required (Fintype.card I) * original D A W V < W.amount) :
    Edits.threshold (Fintype.card (K × Fin d)) C *
      ((flow E D W Y).charge h + (∑ j, |Linear.Edit.net (Tiles.items h D Y b) (fun _ => 1) j|) + cap E V)
      < ∑ u, (Tiles.items h D Y b u).length := by
  have hs : 0 < (E.scale:ℝ) := by exact_mod_cast hc.sized.scale
  have hl := Nat.cast_lt (α := ℝ) |>.mpr (hc.sufficient hp hf hn)
  rw [hc.length,← mul_lt_mul_iff_right₀ hs,mul_left_comm,mul_add,mul_add (E.scale:ℝ)]
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_mul E.scale,
    Nat.cast_mul E.scale,Nat.cast_mul E.scale] at hl
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hc.charge (mul_le_mul_of_nonneg_left hc.norm hs.le)) le_rfl)
    (Nat.cast_nonneg _)) hl

theorem Table.request (hc : Table E k h D A W V Y b)
    (hp : PricePlan d k (Fintype.card (K × Fin d) + Fintype.card I) 0 E.edge C)
    (he : E.Priced d (Fintype.card (K × Fin d)) (Fintype.card I) C)
    (hf : E.scale * failures E D W ≤ W.amount)
    (hn : E.required (Fintype.card I) * original D A W V < W.amount) :
    Selected h (sites Y) (lots h D Y b) E.copies E.requests := by
  rw [he.copies,he.requests]
  refine Edits.edit_selection h k E.edge E.size C _ (sites Y) (lots h D Y b)
    (flow E D W Y) (fun _ => 1) (cap E V) hc.horizon (by unfold weight; omega) hp
    (fun u => (hc.valid u).1) (fun u => (hc.valid u).2) (fun _ => zero_le_one) hc.fits ?_
  simpa only [one_mul] using hc.paid he hf hn

theorem band_request : BandRequest := by
  intro d I K U _ _ E k h C D A W V Y b hc
  exact hc.request

end VASS.Ordinary.Travel.Pricing.Tiles
