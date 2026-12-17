import Proofs.Upper.RenewalPrice.Cost
import Proofs.Upper.PhysicalRetention.Theorem

/-! Choose the scales and fit every rule to the same
level-three allowance. The number of outer tests was
fixed independently of these choices. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds

namespace RR

variable {I : Type} {F : Family I} {D P K X : I → ℕ}

theorem size_spec (k g u t w : ℕ) (p : Input) :
    let J := size k g u t w p
    let W := bands k g u t w p
    (p.L+1)*(p.L+1) ≤ J ∧ supportSize p.d (p.L+1) ≤ J ∧ cost k g p ≤ J ∧ W ≤ J ∧
      (p.L+1)*(2*W+1) ≤ J ∧ allUnits p.d p.P p.k ≤ J ∧ Fintype.card (Kind p.d p.P) ≤ J+1 := by
  dsimp only [size]
  omega

theorem ratio_bound (t w L : ℕ) (β : ℝ) (hβ : 0 < β) :
    ((price t L:ℝ)+2)*((price w L:ℝ)*β) ≤ (ratio t w L:ℝ)*β := by
  unfold ratio
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hβ.le) (by positivity)

end RR

theorem renewal_price : RenewalPrice := by
  intro s
  obtain ⟨q,hq⟩ := renewal_tests s
  refine ⟨q,?_⟩
  intro e f w
  obtain ⟨t,hini⟩ := initial_region
  obtain ⟨g,hmark⟩ := marked_support
  obtain ⟨k,hk,hphys⟩ := uniform_physical uniform_prices
  obtain ⟨u,hbands⟩ := gap_bands
  obtain ⟨v,_,htest⟩ := Reservation.test_size e
  let z := v+e+f
  obtain ⟨h,hlater⟩ := RR.later k g u t w z
  refine ⟨h,?_⟩
  intro d P L c r G A H Z T β V sc hs hP hz hrow hT hrange hr ih hw hβ
  have ht : T.card ≤ d := by simpa using Finset.card_le_univ T
  let p : RR.Input := ⟨d,P,L,Z.width,T.card,sc.dim,hP,hz,ht⟩
  let J := RR.size k g u t w p
  let N := allUnits d P T.card
  let C := RR.cost k g p
  let U := (RR.ratio t w L:ℝ)*β
  let μ := fun b => price z (creditSize J+b)
  have h₁ : 1 ≤ price k L := (hk.trans (Nat.le_add_left ..)).trans (selectionCost.ge ..)
  have hC : 1 ≤ C := by
    unfold C RR.cost
    have h' : 1 ≤ price k p.L := h₁
    exact (h'.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))).trans (elementary_ge ..)
  have hu : 0 < U := by unfold U RR.ratio; positivity
  obtain ⟨B,hB⟩ := hbands d C (RR.ratio t w L) U β hC hu le_rfl
  obtain ⟨hsq,hsize,hcost,hW,hcount,hN,hkind⟩ := RR.size_spec k g u t w p
  have hL : L ≤ creditSize J :=
    ((Reservation.square_le L).trans hsq).trans (creditSize_ge J)
  have ht' := htest d (creditSize J) P (sc.dim.trans hL) (hP.trans hL)
  have hμ (b : ℕ) : price v (creditSize J+b) ≤ μ b :=
    price.mono (by unfold z; omega) le_rfl
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,rank_empty] at hT
    omega
  have hdata : SupportData G A H Z T B U P (L+1) J N g :=
    ⟨sc.space,hne,hrow,hN,hsize,price k L,RR.bands k g u t w p,β,h₁,
      fun R => hphys G A R P L sc.dim hP sc.length sc.updates,hC,hcost,hW,hB⟩
  have htrial : TrialRules G A H Z T B U P (L+1) J N c r e f s g μ :=
    ⟨hdata,hmark,Reservation.scene_mono sc hL,hs.mono hL,hrange,hr,hP.trans hL,ih,hw,
      fun _ _ hh => price.mono le_rfl (Nat.add_le_add_left hh _),
      fun b => (ht'.positive b).trans (hμ b),fun b => (ht'.cap b).trans (hμ b),
      fun _ => price.mono (by unfold z;omega) (Nat.le_add_right ..),
      fun b => (ht'.failed b).trans (hμ b),
      fun _ => price.mono (by unfold z;omega) le_rfl⟩
  exact ⟨B,U,J,N,g,t,μ,⟨htrial,hini,sc,hP,hT,Nat.le_succ _,hkind,hsq,_,_,hB,hcount⟩,
    hq d P _ ht,RR.ratio_bound t w L β hβ,hlater p⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
