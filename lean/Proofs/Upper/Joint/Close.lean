import Proofs.Upper.Joint.Scale

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

def width (B : ℕ) := 5*B*B+B

def limit (B : ℕ) := box (width B) (width B) B

def scale (B : ℕ) := 1+limit B+B*(width B*limit B)

namespace Model

variable (M : Model d) [DecidableEq M.X]

def locked : M.R ⊕ Fin d ⊕ Fin d → M.X → ℤ
  | .inl j => M.row j
  | .inr (.inl i) => one (M.left i)
  | .inr (.inr i) => one (M.right i)

variable {M}

theorem lock_eq (h : M.Valid s B T) (hb : 0 < B) (hx : Bounded B s.first)
    (hy : Bounded B s.last) : Fits B M.locked ∧ SmallReadings B M.locked M.old := by
  constructor
  · rintro (j|i|i) a
    · exact h.coeff _ _
    · exact one_fits _ _ hb
    · exact one_fits _ _ hb
  · rintro (j|i|i)
    · exact h.rhs j
    · rw [locked,read_one,Int.natAbs_natCast]
      rw [← h.start] at hx;exact hx i
    · rw [locked,read_one,Int.natAbs_natCast]
      rw [← h.finish] at hy;exact hy i

omit [DecidableEq M.X]

theorem caps (h : M.Valid s B T) (hd : d ≤ B) (hs : s.size ≤ B) :
    Fintype.card M.X ≤ width B ∧
      box (Fintype.card M.X) (Fintype.card (M.R ⊕ Fin d ⊕ Fin d)) B ≤ limit B := by
  have h₁ := h.cols.trans (Nat.mul_le_mul_left _ hs)
  have h₂ := h.rows.trans (Nat.mul_le_mul_left _ hs)
  have h₃ : Fintype.card M.X ≤ width B := h₁.trans (Nat.le_add_right ..)
  refine ⟨h₃,box_mono h₃ ?_ le_rfl⟩
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,width]
  omega

theorem close (h : M.Valid s B T) (hb : 0 < B) (hd : d ≤ B) (hs : s.size ≤ B)
    (hx : Bounded B s.first) (hy : Bounded B s.last) (hT : limit B < T) :
    s.Closed (B*scale B*scale B*s.size) := by
  classical
  obtain ⟨ha,he⟩ := lock_eq h hb hx hy
  obtain ⟨hi,hj⟩ := caps h hd hs
  obtain ⟨v,hv,hw,hm⟩ := simultaneous_large ha he hi hj hT (le_refl (scale B))
  have h₁ : M.input v = s.first := by
    rw [← h.start]
    funext i
    have e := hv (.inr (.inl i))
    rw [locked,read_one,read_one] at e
    exact Int.ofNat_inj.mp e
  have h₂ : M.output v = s.last := by
    rw [← h.finish]
    funext i
    have e := hv (.inr (.inr i))
    rw [locked,read_one,read_one] at e
    exact Int.ofNat_inj.mp e
  have hk := h.restore v (scale B) (by unfold scale;omega) (fun j => hv (.inl j)) hw hm
  rw [h₁,h₂] at hk
  exact hk

end Model
end VASS.Ordinary.Raw.Chain
