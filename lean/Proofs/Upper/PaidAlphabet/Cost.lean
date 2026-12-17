import Statements.PaidAlphabet

/-! The count grows by a fixed factor when a letter is added, independently of the length of the word. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)} {I : Entrances G A L}

theorem base_pos (d e : ℕ) : 1 ≤ testBase d e := by
  unfold testBase
  exact Nat.mul_pos (by omega) (by omega)

theorem test_step (hs : 0 < t) :
    max ((2*d+1)*blockCost d (testBase d e ^ t) e) (testBase d e ^ t)+1 ≤
      testCost d e t := by
  let k := testBase d e ^ t
  have h₀ : testBase d e ≤ k := by
    simpa using Nat.pow_le_pow_right (base_pos d e) hs
  have hk : 1 ≤ k := (base_pos d e).trans h₀
  have hd : d ≤ k :=
    (show d ≤ d+e+4 by omega).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2*d+2)).trans h₀)
  have he : e ≤ e*k := Nat.le_mul_of_pos_right _ hk
  have h₁ : blockCost d k e ≤ (d+e+4)*k := by
    unfold blockCost fragmentCost
    rw [show d+e+4 = d+1+(e+3) by omega,Nat.add_mul (d+1) (e+3),Nat.add_mul e 3]
    omega
  have h₂ : k ≤ (d+e+4)*k := Nat.le_mul_of_pos_left _ (by omega)
  have h₃ : (d+e+4)*k ≤ (2*d+1)*((d+e+4)*k) := Nat.le_mul_of_pos_left _ (by omega)
  have h₄ := Nat.mul_le_mul_left (2*d+1) h₁
  unfold testCost
  rw [pow_succ']
  change max ((2*d+1)*blockCost d k e) k + 1 ≤ (2*d+2)*(d+e+4)*k
  rw [Nat.mul_assoc,Nat.succ_mul (2*d+1)]
  omega

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
