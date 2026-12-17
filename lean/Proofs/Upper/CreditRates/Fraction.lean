import Statements.CreditRates
import Proofs.Upper.PendingChoice.Theorem

/-! One uniform inverse works for both the distribution of
shares and the decrease of the remaining nominal weight. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω : Finset (Letter d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)

theorem creditSize_ge (J : ℕ) : J ≤ creditSize J :=
  (by omega : J ≤ 2*(J+1)).trans (Nat.le_self_pow (by decide : 7 ≠ 0) _)

namespace fraction

theorem pos (J : ℕ) : 0 < fraction J := by unfold fraction; positivity

theorem half {n J : ℕ} (hn : n ≤ J+1) : (n:ℝ)*fraction J ≤ 1/2 := by
  rw [fraction,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h : (n:ℝ) ≤ J+1 := by exact_mod_cast hn
  linarith only [h]

theorem unit (J : ℕ) : fraction J ≤ 1 := by
  have h := half (Nat.succ_pos J)
  norm_num at h
  exact h.trans (by norm_num)

theorem of_reciprocal (h : 1 ≤ ((J:ℝ)+1)*α) : fraction J ≤ α := by
  rw [fraction,div_le_iff₀ (by positivity)]
  linarith only [h]

theorem of_unit (hN : N ≤ J) : fraction J ≤ 1/((N:ℝ)+1) := by
  apply of_reciprocal
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.succ_le_succ hN

theorem seventh (hl : creditSize J ≤ L) : 1 ≤ ((L:ℝ)+1)*(fraction J)^7 := by
  have he : (creditSize J : ℝ) * (fraction J)^7 = 1 := by
    unfold creditSize fraction
    push_cast
    rw [← mul_pow,mul_one_div_cancel (by positivity),one_pow]
  exact he.ge.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl.trans (Nat.le_succ _))
    (pow_nonneg (pos _).le _))

theorem reciprocal (hl : creditSize J ≤ L) : 1 ≤ ((L:ℝ)+1)*fraction J :=
  (seventh hl).trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (pos J).le (unit J) (by decide)) (by positivity))

theorem start (hn : n ≤ J+1) : 1/2 + (n:ℝ)*fraction J ≤ 1 := by
  linarith only [half hn]

theorem step (hn : 1/2 + ((n:ℝ)+1)*fraction J ≤ σ) (hβ : β ≤ fraction J) :
    1/2 + (n:ℝ)*fraction J ≤ σ-β := by
  linarith only [hn,hβ]

end fraction

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
