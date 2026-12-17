import Proofs.Upper.Playback.Round
import Proofs.Upper.Mixed.Repeat

namespace VASS.Ordinary.Travel.Pool

open Linear Linear.Ordered Finset

variable {d n L V M E p K B U N D : ℕ} {G H w u r b : List (Arc d)}
    {S : Finset (Fin d)} {x : Row d} {v : Stock d} {P : Pool d n}

theorem loss {a b : ℤ} (t D : ℕ) (he : 0 < E) (ha : E*(a-K*b).natAbs ≤ M*(K*V)) :
    (((t*D : ℕ) : ℤ)*a - ((t*K : ℕ) : ℤ)*(D*b)).natAbs ≤ deviation t K D M V E := by
  have heq : ((t*D : ℕ) : ℤ)*a - ((t*K : ℕ) : ℤ)*(D*b) = ((t*D : ℕ) : ℤ)*(a-K*b) := by
    push_cast;ring
  rw [heq,Int.natAbs_mul,Int.natAbs_natCast,deviation,Nat.le_div_iff_mul_le he]
  rw [Nat.mul_comm _ E,Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left _ ha).trans (by apply le_of_eq;ring)

theorem play : PlayRule := by
  intro d n G S p x P B V K U E t D M a hv he hx h hm A
  obtain ⟨u,hu,hl,hz⟩ := round h hx a univ
  have h₁ := hl.trans (Nat.mul_le_mul_right U hm)
  have h₂ (i : Fin d) :
      (effect (copies u (t*D)) i - ((t*K : ℕ) : ℤ)*P.move a D i).natAbs ≤ A := by
    rw [effect_copies,move]
    exact loss t D he ((hz i).trans (Nat.mul_le_mul_right _ hm))
  refine ⟨_,hu.iterate (t*D),?_,?_,h₂,?_⟩
  · rw [copies_length]
    exact Nat.mul_le_mul_left _ h₁
  · intro i
    rw [effect_copies,Nat.cast_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  · intro r s hr i
    have hh := (Raw.Exchange.copies_range hu.trace.subset h₁ hv hr i).1
    have := h₂ i
    omega

end VASS.Ordinary.Travel.Pool
