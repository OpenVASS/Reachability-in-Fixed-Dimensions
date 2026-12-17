import Proofs.Upper.TreePrice.Static
import Proofs.Upper.TreePrice.Prepare

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Finset Matrix

variable {d k l L B C D H M R E n p h : ℕ} {I J K O P N : Type}
  {S : Setup} {t : K → Term d I J} {c : K → Finset O}
  {A : K → O → Arc d → ℤ} {V : K → N → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {b θ : ℝ} {x : K → ℝ} {ρ : O → ℝ} {f : K → List (Arc d)}
variable [Fintype I] [Fintype O] [Fintype N] [Fintype P] [Fintype J] [Fintype K]

theorem tree_estimate_of_card
    (hs : S.Prepared d (Fintype.card J) (Fintype.card N) p h E M D R)
    (hr : ∀ a, LocalRows S (t a) (c a) (A a) (V a) (U a) ρ b θ p M R)
    (hk : Fintype.card K ≤ (p+1)^(h+1)) (hb : 0 ≤ b) (ht : b ≤ θ) (hx : 0 ≤ x) :
    TreeEstimate t A V U S.coeff E θ x := by
  classical
  let z := univ.biUnion c
  have hz (a : K) : c a ⊆ z := subset_biUnion_of_mem c (mem_univ a)
  have hsize : z.card ≤ p * Fintype.card K := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun a _ => (hr a).width)).trans (by simp [Nat.mul_comm])
  have hrows : Fintype.card (↥z ⊕ K × N) + Fintype.card K * Fintype.card J ≤ S.rows := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe]
    refine le_trans ?_ ((Nat.mul_le_mul_left _ hk).trans hs.rows)
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm (Fintype.card N),Nat.mul_comm (Fintype.card J)]
    gcongr
  have rules : Rules S t (joint z A V) U b θ E M D R := {
    valid := hs.valid.fewer hk
    tests := hs.tests.fewer hk
    rows := hrows
    ready := fun a => (hr a).ready
    counters := fun a => (hr a).counters
    small := fun a => (hr a).small
    limited := fun a => (hr a).joint_limited z
    static := joint_static (hk.trans hs.count) hs.bound hz hr
    floor := hb
    rate := hb.trans ht
    precision := hs.precision }
  have he := real_price S t (joint z A V) U b θ E M D R x rules ht
    ((rayLimit_mono hk ((Nat.le_add_right _ _).trans hrows)).trans hs.rays) hx
  rw [Estimate,joint_imbalance hz (fun a => (hr a).outside) t V hx] at he
  exact he

end VASS.Ordinary.Travel.Pricing.Shorten
