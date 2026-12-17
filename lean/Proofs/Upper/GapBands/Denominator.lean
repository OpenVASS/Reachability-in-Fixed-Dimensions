import Statements.GapBands
import Proofs.Upper.FundedFragments.Theorem

/-! The denominator grows by a fixed power at each of d+1
steps. Use an explicit power of a common integer instead of
iterating an arbitrary elementary majorant. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}

namespace Bands

def radix (d C W : ℕ) := d + 4*C + W + 1

def exponent (d n : ℕ) := (d+3)^(n+1)

def denom (d C W n : ℕ) := radix d C W ^ exponent d n

def lower (d C W n j : ℕ) := (4*C*denom d C W n)^(d+2-j)

theorem cost : ∃ e, ∀ d C W, denom d C W (d+1) ≤ elementary e (d+C+W) := by
  let z (i : ℕ × ℕ × ℕ) := i.1+i.2.1+i.2.2
  have h := elementary_start z
  have hd : Bounds.Within (elementaryFamily z) Prod.fst :=
    h.lower (by intro i;unfold z;omega)
  have hc : Bounds.Within (elementaryFamily z) (fun i => i.2.1) :=
    h.lower (by intro i;unfold z;omega)
  have hw : Bounds.Within (elementaryFamily z) (fun i => i.2.2) :=
    h.lower (by intro i;unfold z;omega)
  have hb := ((hd.add ((Bounds.Within.const 4).mul hc)).add hw).add (.const 1)
  have he := (hd.add (.const 3)).pow ((hd.add (.const 1)).add (.const 1))
  obtain ⟨e,hc⟩ := hb.pow he
  exact ⟨e,fun d C W => hc (d,C,W)⟩

theorem exponent_le (d n : ℕ) : d+3 ≤ exponent d n :=
  Nat.le_self_pow (Nat.succ_ne_zero n) _

theorem start (d C W n : ℕ) : radix d C W ≤ denom d C W n :=
  Nat.le_self_pow (by have := exponent_le d n;omega) _

theorem positive (d C W n : ℕ) : 1 ≤ denom d C W n :=
  le_trans (by unfold radix;omega) (start ..)

theorem mono (d C W : ℕ) : Monotone (denom d C W) :=
  fun _ _ h => Nat.pow_le_pow_right (by unfold radix;omega)
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ h))

theorem next (d C W n : ℕ) : d * lower d C W n 0 ≤ denom d C W (n+1) := by
  have h := exponent_le d n
  unfold lower denom
  rw [Nat.sub_zero]
  have h₁ : 4*C ≤ radix d C W := by unfold radix;omega
  have h₂ : d ≤ radix d C W := by unfold radix;omega
  apply le_trans (Nat.mul_le_mul h₂ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h₁) _))
  rw [← pow_succ',← pow_mul,← pow_succ']
  apply Nat.pow_le_pow_right (by unfold radix;omega)
  rw [show exponent d (n+1) = exponent d n * (d+3) from pow_succ ..]
  nlinarith

theorem lower_base (hc : 1 ≤ C) (d W n : ℕ) :
    1 ≤ 4*C*denom d C W n := Nat.mul_pos (by omega) (positive ..)

theorem lower_le (hj : j ≤ d+1) :
    4*C*denom d C W n ≤ lower d C W n j := Nat.le_self_pow (by omega : d+2-j ≠ 0) _

theorem lower_step (hj : j ≤ d) :
    lower d C W n j = 4*C*denom d C W n * lower d C W n (j+1) := by
  unfold lower
  rw [show d+2-j = d+2-(j+1)+1 by omega,pow_succ']

end Bands

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
