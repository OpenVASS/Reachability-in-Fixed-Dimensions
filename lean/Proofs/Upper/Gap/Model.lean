import Proofs.Upper.Gap.Select
import Proofs.Upper.Joint.Join
import Proofs.Upper.Joint.Close

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


namespace Gap

variable {A C D P R U W : ℕ}

def lengthBudget (c P R : ℕ) := elementary c R + P*2^R*2^R

structure FitsGap (A : Model d) (s : Chain d) (c P R T : ℕ) : Prop where
  cols : Fintype.card A.X ≤ 5*P*s.size
  rows : Fintype.card A.R + d ≤ 5*P*s.size
  coeff : Fits (2^P) A.row
  rhs : SmallReadings (2^(R+P)) A.row A.old
  start : A.input A.old = s.first
  finish : A.output A.old = s.last
  restore : ∀ v, A.Same v → Bounded (portLimit R) v → A.Large P T (2^R) v →
    s.Exec (A.input v) (A.output v) (lengthBudget c P R*s.size)

variable {c : ℕ} {H F : Model d}

theorem of_ports (h : H.Ports J P R (elementary c R)) : FitsGap H (visit J) c P R T := by
  refine ⟨by simpa [size] using h.cols,by simpa [size] using h.rows,h.coeff,h.rhs,
    h.start,h.finish,?_⟩
  intro v he hv _
  refine Exec.weaken (s := visit J) (h.restore v he hv) ?_
  rw [size,mul_one]
  exact Nat.le_add_right ..

theorem of_valid (h : H.Valid s D T) (hp : D ≤ P) : FitsGap H s c P R T := by
  have he := Nat.mul_le_mul_right s.size (Nat.mul_le_mul_left 5 hp)
  refine ⟨h.cols.trans he,h.rows.trans he,fun j i => (h.coeff _ _).trans (hp.trans (exp _)),
    fun j => (h.rhs j).trans ((hp.trans (Nat.le_add_left _ R)).trans (exp _)),
    h.start,h.finish,?_⟩
  intro v hs hv hm
  have hb : portLimit R ≤ 2^R*2^R := by
    rw [← pow_add]
    exact exp_mono (by omega)
  have hg := h.restore v (2^R) (Nat.pow_pos (by decide)) hs (hv.mono hb)
    (fun i hi => (Nat.mul_le_mul_left _ hp).trans (hm i hi))
  refine hg.weaken (Nat.mul_le_mul_right _ ?_)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)).trans (Nat.le_add_left ..)

end Gap
end VASS.Ordinary.Raw.Chain
