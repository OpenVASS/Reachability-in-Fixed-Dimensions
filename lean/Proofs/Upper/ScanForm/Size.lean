import Proofs.Upper.ScanForm.Sheet
import Mathlib.Tactic.Linarith

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

namespace Scan

variable {k : Segment d} {s : List (Segment d)} {b : Row d}

theorem counts (h : Scan G J V K W S Q T D p q U b s) (hd : d ≤ K) :
    Fintype.card (form C J s).Y ≤ s.length*(K+1) ∧
    Fintype.card (form C J s).U ≤ s.length*(K*(K+1)) := by
  induction h with
  | nil => simp [form,blank]
  | @cons k s _ _ _ hk _ _ ih =>
    have hu : Fintype.card ↥(J \ k.part.waiting) ≤ K :=
      (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans hd)
    rw [form,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    change Fintype.card (Option k.Y ⊕ (form C J s).Y) ≤ _ ∧
      Fintype.card (Head k J ⊕ (form C J s).U) ≤ _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
      add_comm (Fintype.card k.Y+1) _,add_comm (_*_) (Fintype.card (form C J s).U)]
    exact ⟨Nat.add_le_add ih.1 (Nat.add_le_add_right hk.vars _),
      Nat.add_le_add ih.2 (Nat.mul_le_mul hu (Nat.add_le_add_right hk.times _))⟩

theorem cube (h : Scan G J V K W S Q T D p q U b s) (hd : d ≤ K) (hs : s.length ≤ K) :
    Fintype.card (form C J s).Y ≤ scanSize K ∧ Fintype.card (form C J s).U ≤ scanSize K := by
  have he := counts (C := C) h hd
  unfold scanSize
  exact ⟨he.1.trans ((Nat.mul_le_mul_right _ hs).trans (by nlinarith [Nat.zero_le (K^3)])),
    he.2.trans ((Nat.mul_le_mul_right _ hs).trans (by nlinarith))⟩

theorem price : 2^K ≤ 2^(scanSize K) := by
  apply Nat.pow_le_pow_right (by decide)
  unfold scanSize
  nlinarith [Nat.zero_le (K^3)]

theorem cost : K*2^K ≤ 2^(scanSize K) := by
  apply (Nat.mul_le_mul_right (2^K) (show K ≤ 2^K from Nat.lt_two_pow_self.le)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold scanSize
  nlinarith [Nat.zero_le (K^3)]

theorem steps (hk : k.Valid G J V H K W S Q T D) (v : List (Check d))
    (hv : v ⊆ k.part.stops) (i : Fin d) (j : k.Y) :
    (k.stepSum v i j).natAbs ≤ v.length*2^K := by
  induction v with
  | nil => simp [Segment.stepSum]
  | cons z v ih =>
    change (k.step z i j + k.stepSum v i j).natAbs ≤ _
    rw [List.length_cons,Nat.succ_mul,add_comm (_*_) _]
    apply (Int.natAbs_add_le ..).trans
    exact Nat.add_le_add (hk.coeff _ (hv (by simp)) i j) (ih (fun _ ht => hv (by simp [ht])))

theorem step_cost (hk : k.Valid G J V H K W S Q T D) (i : Fin d) (j : k.Y) :
    (k.stepSum k.part.stops i j).natAbs ≤ 2^(scanSize K) :=
  (steps hk _ (fun _ hx => hx) i j).trans ((Nat.mul_le_mul_right _ hk.times).trans cost)

end Scan
end
end VASS.Ordinary.Raw.Terminal
