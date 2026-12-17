import Proofs.Upper.GroupTable.Next

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

variable {G T V : ℕ → ℕ}

theorem Increments.table (h : Increments a) (hf : Enough a f) (hs : ShortAt d k q f)
    (hd : d ≤ q) (hj : j ≤ q) (hl : l ≤ q) (hx : q ≤ x) (hL : L ≤ x) (hw : w ≤ x) (n : ℕ) :
    ∃ G T V, G 0 = w ∧ Table d k j l L n (f^[3*(n+1)] x) G T V := by
  induction n generalizing x w with
  | zero =>
    obtain ⟨B,H,_,hs',hb,hh,_⟩ := h.step hf hs hd hj hl hx hL hw
    refine ⟨fun _ => w,fun _ => B,fun _ => H,rfl,fun _ _ => hs',fun _ _ => hb,
      fun _ _ => hh,?_,?_⟩ <;> intro i hi <;> omega
  | succ n ih =>
    obtain ⟨B,H,w',hs',hb,hh,hm,he,hw'⟩ := h.step hf hs hd hj hl hx hL hw
    have hz : x ≤ f^[3] x := iterate_nat_le hf.ge (Nat.zero_le 3) _
    obtain ⟨G,T,V,hg,ht⟩ := ih (hx.trans hz) (hL.trans hz) hw'
    have hu : f^[3] x ≤ f^[3*(n+1)] (f^[3] x) := iterate_nat_le hf.ge (Nat.zero_le _) _
    rw [Nat.mul_succ,iterate_add_apply]
    exact ⟨_,_,_,rfl,ht.cons hs' (hb.trans hu) (hh.trans hu) (hm.trans_eq hg.symm)
      (he.trans_eq hg.symm)⟩

theorem group_table : GroupTable := by
  obtain ⟨a,h⟩ := increments
  refine ⟨a,?_⟩
  intro d k q x j l L n hd hx hj hl hL f hf hs
  obtain ⟨G,T,V,_,ht⟩ := h.table hf hs hd hj hl hx hL (Nat.zero_le x) n
  exact ⟨G,T,V,ht⟩

end CI

end VASS.Ordinary.Travel.Pricing
