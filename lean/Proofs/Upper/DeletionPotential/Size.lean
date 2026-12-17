import Statements.DeletionPotential
import Proofs.Upper.PaidDeletion.Theorem

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}

variable [Fintype K]

theorem lengthSum_append (h : ∀ a, (f a ++ g a).Perm (w a)) :
    lengthSum w = lengthSum f + lengthSum g := by
  rw [lengthSum,lengthSum,lengthSum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [← (h a).length_eq,List.length_append]

theorem active_le (e : K → Holding d) : activeCount e ≤ Fintype.card K := by
  have he (a : K) : (e a).active ≤ 1 := by cases e a <;> simp [Holding.active]
  simpa [activeCount] using Finset.sum_le_sum (s := Finset.univ) fun a _ => he a

theorem active_revise (h : ∀ a, Holding.Revision (Q a) L (e a) (y a) (f a)) :
    activeCount y = activeCount e :=
  Finset.sum_congr rfl fun a _ => (h a).active

theorem peaks_revise (h : ∀ a, Holding.Revision (Q a) L (e a) (y a) (f a)) :
    peaks y ≤ peaks e + Fintype.card K * L := by
  have he (a) : 1 + (y a).peak ≤ (1 + (e a).peak) + L := by
    rw [add_assoc]
    exact Nat.add_le_add_left (h a).peak _
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun a _ => he a
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hs
  simp only [peaks,peakCharge,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  omega

theorem reduce_size (h : ∀ a, Holding.Revision (Q a) L (e a) (y a) (f a))
    (hl : 1 ≤ lengthSum f) (hc : Fintype.card K * L ≤ C) :
    size y < size e ∧ peaks y + C * size y ≤ peaks e + C * size e := by
  have hs : size e = size y + lengthSum f := lengthSum_append fun a => (h a).split
  have he := peaks_revise h
  have hu := Nat.le_mul_of_pos_right C hl
  rw [hs,Nat.mul_add]
  omega

end VASS.Ordinary.Travel.Pricing.Shorten
