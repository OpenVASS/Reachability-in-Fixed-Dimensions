import Statements.RankThreeFloor
import Proofs.Upper.PlanarInterval.Theorem
import Proofs.Upper.RankEases.Theorem

/-! Each piece inherits its precise starting stock. Omitting tests
on that piece is sound for every answer because the replacement
preserves the total and does not increase the variation. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain Redemption Linear.Ledger

variable {d L M P n a b i j r k p q s h B N T z c f g X : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}
    {l u v w : List (Arc d)} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}
    {α β : Config d} {m₁ m₂ : List (Stock d)} {k₁ k₂ n₁ n₂ : ℕ} {ν : ℕ → ℕ}

namespace Piece

def BelowRank (G : List (Arc d)) (A : Chunk d) (H : Space d) (S : Finset (Fin d))
    (μ R : ℕ → ℕ) (k : ℕ) :=
  ∀ D, D ⊂ S → rankOn H D < rankOn H S →
    ∀ a b x m, b ≤ A.word.length → OfferedList G A a b m →
      x ∈ H → Ledger.Paid D x m → Selects G A D x a b m μ R k 1

theorem omissions (hgo : BelowRank G A H S μ R k) (hM : Monotone μ) (hR : Monotone R)
    (he : RankEases H S x m n) (hb : b ≤ A.word.length)
    (ho : OfferedList G A a b m) (hp : Ledger.Paid S x m) :
    Selects G A S x a b m μ R (n*k) n := by
  induction he generalizing a with
  | nil x _ =>
    cases ho with
    | nil h => simpa only [Nat.zero_mul] using
        (Selects.nil (μ := μ) (R := R) (G := G) (A := A) h (fun i hi => hp.start hi))
  | @cons x m₁ m₂ n D _ hd hr hx _ hf hp' _ ih =>
    obtain ⟨i,_,hi,h₁,h₂⟩ := offered_split ho
    have hl := (hgo D hd hr a i x m₁ (hi.trans hb) h₁ hx hp').restore hf
    have hu := ih h₂ hp.last
    rw [Nat.succ_mul,Nat.add_comm (n*k),Nat.add_comm n 1]
    exact Selects.append hM hR hl hu le_rfl

end Piece

end VASS.Ordinary.Raw.Terminal.Outer
