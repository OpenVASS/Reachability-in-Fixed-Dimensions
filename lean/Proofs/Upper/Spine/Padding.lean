import Proofs.Upper.Spine.Cuts
import Proofs.Upper.Rounding.Guarded

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Rounding Finset

variable {d l r D S P R W T Q : ℕ} {G : List (Arc d)} {J : Finset (Fin d)}
    {A : Spine d l r} {x y : Stocking d} {n : Fin l → Fin r → ℕ}
    {z : Fin (l+1) → Stocking d}

namespace Spine

variable {m : Fin l × Fin r → ℕ}

def used (A : Spine d l r) (k : Fin l) : Finset (Fin r) :=
  univ.filter fun j => (A.cycle k j).isEmpty = false

def activeCycles (A : Spine d l r) (k : Fin l) (j : A.used k) := A.cycle k j.val

def activeCounts (A : Spine d l r) (m : Fin l × Fin r → ℕ) (k : Fin l) (j : A.used k) :=
  m (k,j.val)

theorem simple (ha : A.Valid G J S) (k : Fin l) (j : A.used k) :
    SimpleCycle (A.graph k) (A.activeCycles k j) := by
  rcases ha.cycles k j.val with he|he
  · have h := j.property
    simp [used,he] at h
  · exact he

theorem volume_eq (A : Spine d l r) (m : Fin l × Fin r → ℕ) (k : Fin l) (i : Fin d) :
    volume (A.activeCycles k) (A.activeCounts m k) i = A.gain m k i := by
  let f j := A.matrix i (k,j) * (m (k,j) : ℤ)
  have he : (∑ j ∈ A.used k, f j) = A.gain m k i := by
    apply Finset.sum_subset (subset_univ _)
    intro j _ hj
    have hz : A.cycle k j = [] := by simpa [used] using hj
    simp [f,matrix,hz]
  rw [← he,Finset.sum_subtype _ (p := (· ∈ A.used k)) (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem card (ha : A.Valid G J S) (k : Fin l) : Fintype.card (A.used k) ≤ S :=
  (Fintype.card_subtype_le _).trans (by simpa using ha.width)

theorem single_le (ha : A.Valid G J S) (k : Fin l) :
    single (A.activeCycles k) ≤ S^2 := by
  unfold single
  apply le_trans (sum_le_card_nsmul _ _ S (fun j _ => (ha.short k).2.2 j.val))
  rw [card_univ,smul_eq_mul,sq]
  exact Nat.mul_le_mul_right _ (card ha k)

theorem Fixed.total_le (hm : A.Fixed D Q T S n x y m) (ha : A.Valid G J S) (k : Fin l) :
    total (A.activeCycles k) (A.activeCounts m k) ≤ 2*T*S^4 := by
  unfold Rounding.total
  apply le_trans (sum_le_card_nsmul _ _ (2*T*S^2*S) (fun j _ =>
    Nat.mul_le_mul (hm.size _) ((ha.short k).2.2 j.val)))
  rw [card_univ,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (card ha k)).trans
  exact le_of_eq (by ring)

theorem Fixed.batch (hm : A.Fixed D Q T S n x y m) (hs : Scale P R W S Q T)
    (ha : A.Valid G J S) (hb : A.Basis D) (k : Fin l) :
    total (A.activeCycles k) (A.activeCounts m k) / (D*Q) ≤ S^46 := by
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ 2*T*S^4 := hm.total_le ha k
    _ ≤ 2*(2*(Q*S^40))*S^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs.ceiling)
    _ = Q*(2^2*S^44) := by ring
    _ ≤ D*Q*(S^2*S^44) := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hb.pos)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs.positive _))
    _ = _ := by rw [← pow_add]

theorem Fixed.reserve (hm : A.Fixed D Q T S n x y m) (hs : Scale P R W S Q T)
    (ha : A.Valid G J S) (hb : A.Basis D) (k : Fin l) :
    Rounding.reserve S (D*Q) (A.tour k) [] (A.activeCycles k) (A.activeCounts m k) ≤ Q := by
  unfold Rounding.reserve
  have h := (ha.short k).1.trans
    ((pow_one S).ge.trans (hs.s_pow (show 1 ≤ 46 by decide)))
  have h₁ := (single_le ha k).trans (hs.s_pow (show 2 ≤ 46 by decide))
  have h₂ := hm.batch hs ha hb k
  have h₃ : 4*S^46 ≤ S^48 := by
    rw [show 48 = 2+46 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs.positive 2)
  apply le_trans _ (hs.q_large (show 49 ≤ 128 by decide))
  rw [show 49 = 48+1 by decide,pow_succ,List.length_nil]
  apply Nat.mul_le_mul_right
  omega

theorem Fixed.cost (hm : A.Fixed D Q T S n x y m) (hs : Scale P R W S Q T)
    (ha : A.Valid G J S) (hb : A.Basis D) (k : Fin l) :
    D*Q*(A.tour k).length + total (A.activeCycles k) (A.activeCounts m k) +
      (A.path k).length ≤ T*S^6 := by
  have h₁ : D*Q*(A.tour k).length ≤ T*S^4 := by
    calc
      _ ≤ S*T*S := Nat.mul_le_mul (Nat.mul_le_mul (hb.le ha) hs.q_le) (ha.short k).1
      _ = T*S^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hs.s_pow (by decide))
  have h₂ := hm.total_le ha k
  rw [mul_assoc] at h₂
  have h₃ : (A.path k).length ≤ T*S^4 := (ha.short k).2.1.trans
    (((pow_one S).ge.trans (hs.s_pow (by decide))).trans
      (Nat.le_mul_of_pos_left _ (hs.qpos.trans_le hs.q_le)))
  have h₄ := hs.charge (show 4 < 5 by decide) T
  have h₅ := hs.charge (show 5 < 6 by decide) T
  omega

end Spine
end VASS.Ordinary.Raw.Terminal
