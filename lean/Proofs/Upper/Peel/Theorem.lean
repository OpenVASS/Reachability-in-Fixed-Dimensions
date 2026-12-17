import Proofs.Upper.Peel.Estimate
import Proofs.Upper.Peel.Division
import Proofs.Upper.Peel.Cap
import Proofs.Upper.Trim.Theorem

namespace VASS.Ordinary.Raw.Reward

open Chain Rounding
variable {d m L M N B D E F K T X H p q r : ℕ} {J : Journey d}
    {G W w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Chart d} {σ : ℤ} {z : Row d}
    {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y : Config d}

open Bounds

theorem peel : Peel := by
  obtain ⟨a,ha⟩ := trim
  have h := elementary_start (id : ℕ → ℕ)
  have hm := (Chart.allowance.add (h.mul (h.add h))).add h
  have hD := ((Within.const 2).add (h.mul h)).mul hm
  obtain ⟨b,hb⟩ := h.pair (hD.add ((hD.add (.const 2)).mul (h.mul h)))
  obtain ⟨c,hc⟩ := (h.elementary b).elementary a
  refine ⟨c,?_⟩
  intro d J π i j k σ p w u L F q hL hd hj hS hw hl hu hq he X
  have h₀ : L ≤ elementary b L := (hb L).1
  have h₁ : Peel.norm (Peel.drift L) L ≤ elementary b L := (hb L).2
  have h₂ : 0 < X := Nat.add_pos_left hS.positive _
  have h₃ : 0 < u.length+q := by omega
  have h₄ : u.length+q ≤ X :=
    ((Nat.le_mul_of_pos_right _ hL).trans he.le).trans (Nat.le_add_right ..)
  have hz := hw.tiny hj.updates hl
  obtain ⟨n,hn⟩ := Peel.division hS.unit hS.motion hw.2.2
  have h₅ := Peel.residual hd hj hS hw (hn.le.trans (hz k))
  obtain ⟨N,hN,hkeep⟩ := Peel.cap hz h₅
  obtain ⟨m,C,W,hC,hcount,hs,hW,hW',hen⟩ := hS.supply
  obtain ⟨r,hr,hlo⟩ := hen _ h₃ he
  obtain ⟨P,s,hP,hs',he'⟩ := ha _ _ _ _ _ _ _ _ _ X N q (hL.trans_le h₀)
    (hd.trans h₀) (hj.length.trans h₀) (fun _ e l => (hj.updates _ e l).trans h₀)
    hC (hcount.trans h₀) hW (hW'.trans h₀) hu
    (fun l => (hz l).trans (Nat.mul_le_mul h₀ h₀)) h₂ (by omega) (by omega) hr hlo
    (fun l => (hN l).trans (Nat.mul_le_mul_left _ h₁))
  exact ⟨m,C,W,P,s,hC,hcount,hs,hW,hW',hkeep P hP,fun t =>
    ⟨(hs' t).1,(hs' t).2.trans (Nat.mul_le_mul_left _ (hc L))⟩,he'⟩

end VASS.Ordinary.Raw.Reward
