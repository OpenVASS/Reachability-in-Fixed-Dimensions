import Proofs.Upper.DatedSchedule.Dated

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping Travel.Pricing

variable {d n P D L H C E : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s M F : ℝ} {i : Fin d}
    {K : Type} [Fintype K] {f : Fin n → Stock d} {ρ : ℕ → Stock d}
    {a : ℕ → ℝ} {power : ℕ → ℕ} {W : Schedule S D L O T x s power K}


theorem dated_schedule : DatedSchedule := by
  intro d n P D L C E K fi S T O x s W U a z M F hn hu ho hplan he ha hz
  let B := book U x (List.ofFn W.moves) W.rate a z
  let J := Finset.univ \ U
  let A := Pricing.Data.initial (d+1) d L C E W.size
  obtain ⟨hb,hcap,hmatch,hfixed,hseam⟩ :=
    weighted_account _ _ _ _ _ _ _ _ _ _ _ hu W.actual.paid W.priced W.positive W.jumps ha hz
  obtain ⟨_,m,_,_,_,hc,hr⟩ := hplan
  have rounds : Rounds (d+1) (Fintype.card (Fin d)) (Fintype.card (Tests d P)) m
      (Common.rounds A.width) A := by
    rw [Fintype.card_fin]
    exact hr E he W.size
  have hj : Finset.univ \ J = U := Finset.sdiff_sdiff_eq_self (Finset.subset_univ U)
  have balance : Pricing.Balanced B n (fun k => (W.date k).val) W.terms (W.sample a)
      (Finset.univ \ J) := by
    rw [hj]
    exact W.balances (hu.trans ho) a z
  have h := (W.dated hn ha hb hmatch).observed rounds hcap balance
    (fun i hi t _ => hfixed i (Finset.mem_sdiff.mp hi).2 t)
  rw [hj,W.common_total U] at h
  have hs : 0 ≤ s := (sq_nonneg _).trans W.error
  have hfees := Schedule.size_charge U
    (show 0 ≤ F+2*s from add_nonneg ha.fee (by positivity)) hseam
  have hmass := Schedule.size_charge U (g := fun _ => M) ha.cap (fun _ _ => le_rfl)
  have hc' : 0 ≤ Common.bound m (d+1) := by
    unfold Common.bound Joint.bound Joint.coeff
    positivity
  refine h.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add le_rfl hfees) hmass) le_rfl) hc').trans
    (mul_le_mul_of_nonneg_right hc ?_))
  exact add_nonneg (add_nonneg (add_nonneg (div_nonneg (W.lengths_nn ha) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg ha.fee (by positivity))))
    (mul_nonneg (Nat.cast_nonneg _) ha.cap)) (travel_nonneg _ _)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
