import Proofs.Upper.GroupTable.Growth

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

variable {G T V : ℕ → ℕ}

theorem Increments.step (h : Increments a) (hf : Enough a f) (hs : ShortAt d k q f)
    (hd : d ≤ q) (hj : j ≤ q) (hl : l ≤ q) (hx : q ≤ x) (hL : L ≤ x) (hw : w ≤ x) :
    ∃ B H w', Shortening d k l ((w+1)*L) B H ∧
      (w+1)*B ≤ f^[3] x ∧ 2*endSize d L L H+1 ≤ f^[3] x ∧
      w ≤ w' ∧ lowSize d L H j ≤ w' ∧ w' ≤ f^[3] x := by
  have he : (w+1)*L ≤ f x :=
    (Nat.mul_le_mul (Nat.succ_le_succ hw) hL).trans ((h.product x).trans (hf.step x))
  obtain ⟨B,H,hb,hh,hc⟩ := hs (f x) (hx.trans (hf.ge x)) l _ hl he
  let z := f (f x)
  have hz : x ≤ z := (hf.ge x).trans (hf.ge _)
  have hu := hd.trans (hx.trans hz)
  have ht := hj.trans (hx.trans hz)
  refine ⟨B,H,z+lowSize d L H j,hc,?_,?_,(hw.trans hz).trans (Nat.le_add_right ..),
    Nat.le_add_left ..,?_⟩
  · exact (Nat.mul_le_mul (Nat.succ_le_succ (hw.trans hz)) hb).trans
      ((h.product z).trans (hf.step z))
  · exact (h.access z d L H hu (hL.trans hz) hh).trans (hf.step z)
  exact (h.next z d L H j hu (hL.trans hz) hh ht).trans (hf.step z)

def push (w : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => w
  | i+1 => G i

theorem Table.cons (h : Table d k j l L n z G T V) (hs : Shortening d k l ((w+1)*L) B H)
    (hb : (w+1)*B ≤ z) (hh : 2*endSize d L L H+1 ≤ z)
    (hm : w ≤ G 0) (he : lowSize d L H j ≤ G 0) :
    Table d k j l L (n+1) z (push w G) (push B T) (push H V) where
  shorten
    | 0,_ => hs
    | i+1,hi => h.shorten i (Nat.le_of_succ_le_succ hi)
  removal
    | 0,_ => hb
    | i+1,hi => h.removal i (Nat.le_of_succ_le_succ hi)
  ends
    | 0,_ => hh
    | i+1,hi => h.ends i (Nat.le_of_succ_le_succ hi)
  mono
    | 0,_ => hm
    | i+1,hi => h.mono i (Nat.lt_of_succ_lt_succ hi)
  advance
    | 0,_ => he
    | i+1,hi => h.advance i (Nat.lt_of_succ_lt_succ hi)

end CI

end VASS.Ordinary.Travel.Pricing
