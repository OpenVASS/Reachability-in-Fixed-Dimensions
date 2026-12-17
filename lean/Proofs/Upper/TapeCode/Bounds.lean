import Statements.TapeCode
import Proofs.Upper.LineBound.Bits

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Bits Chain

def cap (B K : ℕ) := (2^(B+1)+1)*K

theorem size_mono {n m L p q : ℕ} (hn : n ≤ m) (hp : p ≤ L) (hq : q ≤ L) :
    large n L p q + sizeLimit n L p q ≤ large m L L L + sizeLimit m L L L := by
  have hh := Nat.mul_le_mul_right L hn
  have h₁ : strip n L ≤ strip m L := Nat.add_le_add_right hh _
  have h₂ : Layers.span n L ≤ Layers.span m L :=
    Nat.add_le_add_right (Nat.add_le_add hh hh) _
  have h₃ : exceptions (Layers.span n L) ≤ exceptions (Layers.span m L) :=
    Nat.mul_le_mul (Nat.add_le_add_right h₂ _) h₂
  have h₄ : surplus (Layers.span n L) ≤ surplus (Layers.span m L) :=
    Nat.mul_le_mul (Nat.add_le_add h₃ h₂) h₂
  have h₅ : residual (strip n L) p q ≤ residual (strip m L) L L := by
    unfold residual
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul (Nat.add_le_add hp hq) (by omega)) h₁) h₁) _
  have h₆ : fixedSize n L p q ≤ fixedSize m L L L :=
    Nat.add_le_add h₅ (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hp hq) _) h₃)
  have h₇ : extent n L p q ≤ extent m L L L :=
    Nat.add_le_add hh (Nat.mul_le_mul hn (Nat.mul_le_mul_right _ h₆))
  have h₈ : fee n L (strip n L) p q ≤ fee m L (strip m L) L L :=
    Nat.add_le_add h₄ (Nat.mul_le_mul hn (Nat.mul_le_mul_right _ h₅))
  unfold large sizeLimit keep
  omega

theorem size_budget : ∃ c, ∀ B K n p q : ℕ, 6 ≤ B → K ≤ B →
    n ≤ cap B K → p ≤ K → q ≤ K →
      large n K p q + sizeLimit n K p q ≤ 2^(B^c) := by
  have h := Small.dim.wide
  have hn : Wide (fun x => cap x.bits x.dim) :=
    (((Small.bits.add (.const 1)).exp).add (.const 1)).mul h
  have ht := hn.mul h
  have hu := ht.add h
  have hs := (ht.add ht).add h
  have he := (hs.add (.const 1)).mul hs
  have hv := (he.add hs).mul hs
  have hr := (((((h.add h).mul ((((hu.add hu).add hu).add hu).add (.const 2))).add hu).add hu).add
    (.const 1))
  have hf := hr.add (((h.add h).add (.const 1)).mul he)
  have hw := ht.add (hn.mul (hf.mul h))
  have hk := (h.add hw).add hw
  have ha := (hv.add (hn.mul (hr.mul h))).add ht
  have hb := ((((hk.add ((h.mul h).add (h.mul h))).add hu).add h).add h).add hf
  obtain ⟨c,hc⟩ := (ha.add hb).bound
  exact ⟨c,fun B K _ _ _ hB hK hn hp hq =>
    (size_mono hn hp hq).trans (hc ⟨B,K,hB,hK⟩)⟩

end VASS.Ordinary.Raw.Reward.Layers.Tape
