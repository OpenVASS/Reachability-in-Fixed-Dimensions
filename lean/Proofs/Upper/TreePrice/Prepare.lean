import Statements.TreePrice
import Proofs.Upper.Box.Slacks
import Mathlib.Tactic.GCongr

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Finset Matrix

variable {d k l L B C D H M R E n p h : ℕ} {I J K O P N : Type}
  {S : Setup} {t : K → Term d I J} {c : K → Finset O}
  {A : K → O → Arc d → ℤ} {V : K → N → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {b θ : ℝ} {x : K → ℝ} {ρ : O → ℝ} {f : K → List (Arc d)}

theorem Setup.Valid.fewer {j n' : ℕ} (hs : S.Valid d j n) (hn : n' ≤ n) : S.Valid d j n' where
  positive := hs.positive
  slots := hn.trans hs.slots
  peaks := (Nat.mul_le_mul_right _ hn).trans hs.peaks
  shorten i hi := hs.shorten i (hi.trans hn)
  bound i hi := hs.bound i (hi.trans hn)
  monotone i hi := hs.monotone i (lt_of_lt_of_le hi hn)
  advance i hi := hs.advance i (lt_of_lt_of_le hi hn)

theorem Setup.Tests.fewer {n' : ℕ} (hs : S.Tests d n E M D R) (hn : n' ≤ n) :
    S.Tests d n' E M D R := by
  refine ⟨hs.1,fun i hi => le_trans ?_ (hs.2 i (lt_of_lt_of_le hi hn))⟩
  unfold testPower buffer weight
  dsimp only
  gcongr

theorem rayLimit_mono {o n' o' : ℕ} (hn : n' ≤ n) (ho : o' ≤ o) :
    rayLimit n' o' L M C E ≤ rayLimit n o L M C E := by
  have hr : rayCount n' o' L M ≤ rayCount n o L M :=
    Linear.box_mono (Nat.add_le_add hn ho) ho le_rfl
  unfold rayLimit multiplier
  dsimp only
  gcongr

end VASS.Ordinary.Travel.Pricing.Shorten
