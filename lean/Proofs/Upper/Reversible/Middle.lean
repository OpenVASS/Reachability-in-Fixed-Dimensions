import Proofs.Upper.Reversible.Size

/-! Static endpoint depth suffices when the inventory pays for both
ends and every tour, with bounded average insertion per round. -/

namespace VASS.Ordinary.Raw.Reversible

open Rounding Journey

variable {d p q b t L B k N M D R : ℕ} {I : Type} [Fintype I]
    {C : I → List (Arc d)} {G H W T w u v : List (Arc d)}
    {x y z : Config d} {n m r : I → ℕ} {S : Finset (Fin d)}
    {J K : Journey d} {A E : End d} {P : Sheet d}

def Enough (C : I → List (Arc d)) (n : I → ℕ) (k b N : ℕ) :=
  (∀ i, rounds b N*(1+k) ≤ n i) ∧ total C n ≤ rounds b N*b

theorem connect (hc : Catalogue G C) (hv : BoundUpdates G b)
    (hk : k ≤ b) (hT : Tour G x.pc T) (he : T.length ≤ k)
    (hw : Walk G x.pc W y.pc) (hw' : W.length ≤ k) (hs : single C ≤ k)
    (hN : 0 < N) (h : Balance C W x y n) (hn : Enough C n k b N)
    (hf : ∀ i ∉ S, Floor G x i) {a c : Config d}
    (hx : Run G x u a) (hy : Run G c v y) (ha : a.pc = x.pc) (hc' : c.pc = y.pc)
    (hu : u.length ≤ endFactor b) (hv' : v.length ≤ endFactor b)
    (hx' : ∀ i ∈ S, depthFactor b ≤ a.stock i)
    (hy' : ∀ i ∈ S, depthFactor b ≤ c.stock i) :
    ∃ w, Run G x w y ∧ w.length ≤ lengthFactor b*N := by
  let t := rounds b N
  have hh : u.length+v.length ≤ 2*endFactor b := by omega
  have h₁ : Walk G x.pc u x.pc := by simpa only [ha] using hx.walk
  have h₂ : Walk G y.pc v y.pc := by simpa only [hc'] using hy.walk
  have h₃ : u.length+v.length ≤ t := hh.trans (Nat.le_add_right ..)
  have ht : N ≤ t := Nat.le_add_left ..
  have hlen := Nat.add_le_add h₃ (Nat.mul_le_mul_left t he)
  rw [show t+t*k = t*(1+k) by rw [mul_add,mul_one]] at hlen
  obtain ⟨m,hm,hm'⟩ := Raw.charge hc h₁ h₂ hT.1 t (fun i => hlen.trans (hn.1 i))
  have h₄ : total C m ≤ t*b := by
    apply le_trans _ hn.2
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hm i)
  have heq (i) : (c.stock i : ℤ) = a.stock i + (t : ℤ)*effect T i +
      volume C m i + effect W i := by
    have hbal := h i
    rw [hm'] at hbal
    rw [hx.effect_eq]
    have := hy.effect_eq i
    omega
  have hg (i) : Floor G a i ∨ reserve b t T W C m ≤ min (a.stock i) (c.stock i) := by
    by_cases hi : i ∈ S
    · exact .inr ((cover (hN.trans_le ht) (hs.trans hk) (he.trans hk) (hw'.trans hk) h₄).trans
        (le_min (hx' i hi) (hy' i hi)))
    · exact .inl ((hf i hi).next hx)
  obtain ⟨w,hw,hl⟩ := guarded_visit G a c T W C m t b (hN.trans_le ht)
    (by rw [ha];exact hT) (by rw [ha,hc'];exact hw) hc.simple hv heq hg
  refine ⟨_,(hx.append hw).append hy,?_⟩
  rw [List.length_append,List.length_append,hl]
  exact length_le hN hh (he.trans hk) (hw'.trans hk) h₄

end VASS.Ordinary.Raw.Reversible
