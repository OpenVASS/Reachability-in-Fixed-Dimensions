import Proofs.Upper.PreparedStage.Stage

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

variable {G T V : ℕ → ℕ}
    {U : ℕ}

theorem prepared_stage : PreparedStage := by
  obtain ⟨a,h⟩ := controls
  obtain ⟨b,ht⟩ := group_table
  refine ⟨a+b,?_⟩
  intro d k q x i j L B hd hq hi hj hl hb f hf hs
  have ha := hf.smaller (Nat.le_add_right a b)
  have hrow := (h q i j q q q q hi hj le_rfl le_rfl le_rfl le_rfl).rows.trans
    (Budget.elementary_index (Nat.le_add_right a b) q)
  have he := (Nat.le_add_right q (a+b)).trans (elementary_ge (a+b) q)
  have hx := hf.ge x
  have hi' := hi.trans hq
  have hj' := hj.trans hq
  have h₁ := h.apply ha hi' hj' hl hb le_rfl le_rfl
  obtain ⟨G,T,V,hv⟩ := ht d k (elementary (a+b) q) (f x) j (rows i j) (f x) (slots i)
    (hd.trans he) (hf.next hq) (hj.trans he) hrow le_rfl f (hf.smaller (Nat.le_add_left b a)) hs
  let z := f^[3*(slots i+1)] (f x)
  have hu : f x ≤ z := iterate_nat_le hf.ge (Nat.zero_le _) _
  have hx' := hx.trans hu
  have hz := hf.ge z
  have h₂ := h.apply ha (hi'.trans hx') (hj'.trans hx') (hl.trans hx') (hb.trans hx')
    le_rfl le_rfl
  have hw := hx'.trans hz
  have h₃ := h.apply ha (hi'.trans hw) (hj'.trans hw) (hl.trans hw) (hb.trans hw) hz le_rfl
  have h₄ : f^[calls i] x = f (f z) := by
    rw [calls,show 3*(slots i+1)+3 = (3*(slots i+1)+1)+1+1 by omega,
      iterate_succ_apply',iterate_succ_apply',iterate_succ_apply]
  rw [h₄]
  exact ⟨_,hv.make h₁ h₂ h₃ (hl.trans hx) hu hz (hf.ge _)⟩

end CI

end VASS.Ordinary.Travel.Pricing
