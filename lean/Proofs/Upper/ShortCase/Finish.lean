import Proofs.Upper.ShortCase.Restore
import Proofs.Upper.ShortCase.Pay

namespace VASS.Ordinary.Raw.Reward.Closed

open Rounding Chain Reversible
variable {d m L M N B D E F K H T X R U V p q r b : ℕ} {J : Journey d}
    {G W w u v f : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {σ : ℤ} {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y z a : Config d}

theorem finish (s : Schedule J K b) (hL : 0 < L) (hk : L ≤ K) (hd : d ≤ L)
    (hj : Served L J) (hS : Sector J π i j k σ F L)
    (h₁ : ratio K H*K ≤ b) (h₂ : Dyadic.reserve (Logarithmic.scale K) (4*factor K H) ≤ b)
    (h₃ : Logarithmic.overhead (Logarithmic.scale K) b (factor K H) ≤ width J π i)
    (hq : Interior.minimum b ≤ q) (hD : L ≤ D)
    (hr : (R+1)*Logarithmic.rate (Logarithmic.scale K) b (factor K H) ≤ q)
    (ht : π.total J.start J.finish ≤ q*(4*unit K))
    (hc : Catalogue J.graph C) (hm : m ≤ L) (hs : single C ≤ L)
    (hw : Walk J.graph J.start.pc W J.finish.pc) (hl : W.length ≤ L)
    (hb : ∀ t, q*Interior.low K ≤ n t ∧ n t ≤ width J π i*H)
    (hy : ∀ l, (J.finish.stock l : ℤ) = J.start.stock l + effect u l +
      (N : ℤ)*effect w l + volume C n l + effect W l)
    (he : a.pc = J.start.pc) (hf : Flat J.graph J.start a D)
    (hu : ∀ l, 8*(effect u l).natAbs ≤ width J π i)
    (ha : ∀ l, min (request b) (J.start.stock l) ≤ a.stock l)
    (hz : ∀ l, effect w l < 0 → 0 < N → width J π i ≤ a.stock l)
    (hx : ∀ l, (a.stock l : ℤ) = J.start.stock l + effect u l + (N : ℤ)*effect w l) :
    ∃ A : Model d, A.Realizes J (schemeCost D + expense K H b) R := by
  have hp (i) : clip (clipped b) J.start i ≤ a.stock i := by
    rw [clip,min_comm]
    exact ha i
  let t := replace s he hp hc (hm.trans hk) (hs.trans hk) hw (hl.trans hk)
  have hn : Balance C W a J.finish n := by
    intro l
    rw [hy,hx]
  apply attach hf hj.updates hd hD
  apply restore (j := j) t (n := n) (hL.trans_le hk) (hd.trans hk) h₁ h₂ h₃ hq hr hn hb
  rcases le_total (effect J.word i).natAbs (π.total J.start J.finish) with h|h
  · left
    unfold width
    omega
  · right
    intro l hm he
    exact funded (wide hS hj.run h hm he) (hx l) (hu l) (hz l)

end VASS.Ordinary.Raw.Reward.Closed
