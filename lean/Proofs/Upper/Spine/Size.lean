import Statements.Spine
import Proofs.Upper.Lattice.Space
import Proofs.Upper.Box.Weights

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Rounding Finset

variable {d l r D S P R W T Q : ℕ} {G : List (Arc d)} {J : Finset (Fin d)}
    {A : Spine d l r} {x y : Stocking d} {n : Fin l → Fin r → ℕ}
    {z : Fin (l+1) → Stocking d}

namespace Scale

variable {a b : ℕ}

theorem spos (h : Scale P R W S Q T) : 0 < S := by have := h.positive;omega

theorem s_pow (h : Scale P R W S Q T) (hab : a ≤ b) : S^a ≤ S^b :=
  Nat.pow_le_pow_right h.spos hab

theorem q_pow (h : Scale P R W S Q T) (hab : a ≤ b) : Q*S^a ≤ Q*S^b :=
  Nat.mul_le_mul_left _ (h.s_pow hab)

theorem charge (h : Scale P R W S Q T) (hab : a < b) (c : ℕ) :
    c*S^a + c*S^a ≤ c*S^b := by
  calc
    _ = c*S^a*2 := by omega
    _ ≤ c*S^a*S := Nat.mul_le_mul_left _ h.positive
    _ = c*S^(a+1) := by rw [pow_succ,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (h.s_pow hab)

theorem q_large (h : Scale P R W S Q T) (ha : a ≤ 128) : S^a ≤ Q :=
  (h.s_pow ha).trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (show 0 < 2 by decide))).trans h.affine)

theorem qpos (h : Scale P R W S Q T) : 0 < Q :=
  (Nat.pow_pos h.spos).trans_le (h.q_large (le_refl _))

theorem q_le (h : Scale P R W S Q T) : Q ≤ T :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos h.spos)).trans h.scale

theorem absorb (h : Scale P R W S Q T) (ha : a < 40) : Q*S^a + Q*S^a ≤ T :=
  (h.charge ha Q).trans h.scale

end Scale

namespace Spine

theorem choose (A : Spine d l r) : ∃ D, A.Basis D := by
  obtain ⟨h,a,c,hp,_,_,hd,_,he⟩ := select_basis A.matrix
  exact ⟨_,h,a,c,by simpa using hd,hp,rfl,he⟩

theorem Basis.pos (hb : A.Basis D) : 0 < D := by
  obtain ⟨_,_,_,_,hd,_⟩ := hb
  exact hd

theorem Basis.le (hb : A.Basis D) (ha : A.Valid G J S) : D ≤ S := by
  obtain ⟨h,a,c,_,_,rfl,_⟩ := hb
  exact ha.minors h a c

theorem Valid.path_le (ha : A.Valid G J S) (k : Fin l) (i : Fin d) :
    (effect (A.path k) i).natAbs ≤ S^2 := by
  rw [sq]
  exact (effect_bound (ha.paths k).subset i S (fun _ e => ha.updates _ e i)).trans
    (Nat.mul_le_mul_right _ (ha.short k).2.1)

theorem Valid.tour_le (ha : A.Valid G J S) (k : Fin l) (i : Fin d) :
    (effect (A.tour k) i).natAbs ≤ S^2 := by
  rw [sq]
  exact (effect_bound ((ha.tours k).1.subset.trans (ha.sub k)) i S
    (fun _ e => ha.updates _ e i)).trans (Nat.mul_le_mul_right _ (ha.short k).1)

theorem sum_le {a : ℕ} (hl : l ≤ S) (f : Fin l → ℤ)
    (hf : ∀ k, (f k).natAbs ≤ Q*S^a) :
    (∑ k, f k).natAbs ≤ Q*S^(a+1) := by
  have hh := sum_abs_le f univ hf
  rw [card_univ,Fintype.card_fin] at hh
  rw [pow_succ,← mul_assoc,mul_comm _ S]
  exact hh.trans (Nat.mul_le_mul_right _ hl)

theorem per_visit (hs : Scale P R W S Q T) (ha : A.Valid G J S) (hb : A.Basis D)
    (k : Fin l) (i : Fin d) :
    (effect (A.path k) i + (↑(D*Q) : ℤ)*effect (A.tour k) i).natAbs ≤ Q*S^4 := by
  apply (Int.natAbs_add_le ..).trans
  apply le_trans _ (hs.charge (show 3 < 4 by decide) Q)
  apply Nat.add_le_add
  · exact (ha.path_le k i).trans ((hs.s_pow (show 2 ≤ 3 by decide)).trans
      (Nat.le_mul_of_pos_left _ hs.qpos))
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    calc
      _ ≤ S*Q*S^2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (hb.le ha)) (ha.tour_le k i)
      _ = _ := by ring

end Spine
end VASS.Ordinary.Raw.Terminal
