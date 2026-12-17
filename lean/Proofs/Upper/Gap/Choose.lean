import Proofs.Upper.Gap.Estimates
import Proofs.Upper.Accounting.Gap
import Proofs.Upper.Joint.Close

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


namespace Gap

variable {A C D P R U W : ℕ}

def degree (D : ℕ) := 4*D+12

def endpoint (D i : ℕ) := (D+2)^(degree D ^ i)

def maximum (D : ℕ) := endpoint D (D*D+1)

theorem step_endpoint (D i : ℕ) : endpoint D (i+1) = (endpoint D i)^(degree D) := by
  rw [endpoint,endpoint,pow_succ (degree D),pow_mul]

theorem endpoint_mono (D : ℕ) : Monotone (endpoint D) := by
  intro i j h
  exact Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right (show 0 < degree D by unfold degree;omega) h)

theorem enough (hb : 2 ≤ B) :
    2*extra (width (B^D)) ≤ B^(degree D) := by
  let P := B^D
  have hp : 0 < P := Nat.pow_pos (by omega)
  have hw : 0 < width P := by unfold width;omega
  have he : width P ≤ 6*P*P := by
    have := Nat.le_mul_of_pos_right P hp
    unfold width
    rw [mul_assoc 5,mul_assoc 6]
    omega
  have h₁ : 64*(6*P*P)*(6*P*P) ≤ B^(degree D) := by
    rw [degree,add_comm,pow_add,mul_comm 4,pow_mul]
    have h₂ : 2304 ≤ B^12 := (by decide : 2304 ≤ 2^12).trans (Nat.pow_le_pow_left hb _)
    apply le_trans _ (Nat.mul_le_mul_right (P^4) h₂)
    exact le_of_eq (by ring)
  exact (extra_le hw).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ he) he).trans h₁)

theorem choose {g : Finset ℕ} (hg : g.card ≤ D*D) :
    ∃ B R, 2 ≤ B ∧ D ≤ B ∧ B^D ≤ R ∧ Avoids g B R ∧
      2*extra (width (B^D)) ≤ R ∧ R ≤ maximum D := by
  let f : Scan.Mark (↥g) := fun i => i.val
  obtain ⟨i,hi,h⟩ := Scan.gap (endpoint_mono D) [f] 0 1
  simp only [mul_one,zero_add] at h
  rw [Fintype.card_coe] at hi
  have h₁ := endpoint_mono D (Nat.zero_le i)
  simp only [endpoint,pow_zero,pow_one] at h₁
  have hb : 2 ≤ endpoint D i := by unfold endpoint;omega
  have hd' : D ≤ endpoint D i := by unfold endpoint;omega
  refine ⟨_,_,hb,hd',?_,?_,?_,endpoint_mono D (Nat.succ_le_succ (hi.trans hg))⟩
  · rw [step_endpoint]
    exact Nat.pow_le_pow_right (by omega) (by unfold degree;omega)
  · intro n hn
    simpa [f] using h ⟨n,hn⟩
  · rw [step_endpoint]
    exact enough hb

end Gap
end VASS.Ordinary.Raw.Chain
