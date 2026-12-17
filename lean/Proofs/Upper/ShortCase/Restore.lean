import Proofs.Upper.ShortCase.Port
import Proofs.Upper.ShortCase.Rate

namespace VASS.Ordinary.Raw.Reward.Closed

open Rounding Chain Reversible
variable {d m L M N B D E F K H T X R U V p q r b : ℕ} {J : Journey d}
    {G W w u v f : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {σ : ℤ} {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y z a : Config d}

def expense (K H b : ℕ) :=
  Interior.size K b (ratio K H) + Logarithmic.cost K b (factor K H)

theorem restore (s : Schedule J K b) {n : Fin s.count → ℕ}
    (hk : 0 < K) (hd : d ≤ K)
    (h₁ : ratio K H*K ≤ b) (h₂ : Dyadic.reserve (Logarithmic.scale K) (4*factor K H) ≤ b)
    (h₃ : Logarithmic.overhead (Logarithmic.scale K) b (factor K H) ≤ X)
    (hq : Interior.minimum b ≤ q)
    (hr : (R+1)*Logarithmic.rate (Logarithmic.scale K) b (factor K H) ≤ q)
    (hn : Balance s.cycles s.path J.start J.finish n)
    (hb : ∀ t, q*Interior.low K ≤ n t ∧ n t ≤ X*H)
    (hc : X ≤ 2*(q*(4*unit K)) ∨
      ∀ l, BothSigns J.graph l → l ≠ j → X ≤ 4*(J.start.stock l + J.finish.stock l)) :
    ∃ A : Model d, A.Realizes J (expense K H b) R := by
  rcases hc with h|h
  · have he : Interior.Ratios K b (ratio K H) q n := by
      refine ⟨hq,fun t => (hb t).1,fun t => (hb t).2.trans ?_⟩
      apply le_trans (Nat.mul_le_mul_right _ h)
      unfold ratio
      exact le_of_eq (by ring)
    obtain ⟨A,hA⟩ := Interior.realize s hd hn he h₁
    exact ⟨A,(hA R).enlarge (Nat.le_add_right ..)⟩
  · have he : Logarithmic.Eligible J.graph J.start.stock J.finish.stock j s.cycles n
        (Logarithmic.scale K) b (factor K H) R := by
      refine ⟨fun t => hr.trans ((Nat.le_mul_of_pos_right q
        (show 0 < Interior.low K by unfold Interior.low;omega)).trans (hb t).1),?_⟩
      intro l hl hj
      apply le_trans (Nat.add_le_add (Logarithmic.total_bound
        (B := X*H) (fun t => (hb t).2) s.single) h₃)
      rw [factor,show X*H*K+X=(H*K+1)*X by ring,
        show 4*(H*K+1)*(J.start.stock l+J.finish.stock l) =
          (H*K+1)*(4*(J.start.stock l+J.finish.stock l)) by ring]
      exact Nat.mul_le_mul_left _ (h l hl hj)
    have h₄ : Dyadic.reserve (Logarithmic.scale K) (4*factor K H) ≤ depthFactor b :=
      h₂.trans ((Nat.le_mul_of_pos_left _ (show 0 < 6 by decide)).trans
        (Nat.le_mul_of_pos_right _ (hk.trans_le s.bound)))
    obtain ⟨A,hA⟩ := Logarithmic.realize s hk hd h₄ hn he
    exact ⟨A,hA.enlarge (Nat.le_add_left ..)⟩

end VASS.Ordinary.Raw.Reward.Closed
