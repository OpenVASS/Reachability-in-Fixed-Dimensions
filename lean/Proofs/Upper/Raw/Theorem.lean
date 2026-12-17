import Proofs.Upper.Raw.End
import Proofs.Upper.Raw.Inventory
import Proofs.Upper.Raw.Bounds
import Proofs.Upper.Rounding.Guarded

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

theorem connect (hc : Catalogue G C) (hv : BoundUpdates G b)
    (hT : Tour G x.pc T) (he : T.length ≤ b) (hw : Walk G x.pc W y.pc)
    (hw' : W.length ≤ b) (hs : single C ≤ b) (ht : 0 < t)
    (h : Balance C W x y n) (hn : ∀ i, t*markFactor b ≤ n i)
    (hk : ∀ i, n i ≤ t*t) (hf : ∀ i ∉ S, Floor G x i)
    {a c : Config d}
    (hx : Run G x u a) (hy : Run G c v y) (ha : a.pc = x.pc) (hc' : c.pc = y.pc)
    (hu : u.length ≤ t*endFactor b) (hv' : v.length ≤ t*endFactor b)
    (hx' : ∀ i ∈ S, t*depthFactor b ≤ a.stock i)
    (hy' : ∀ i ∈ S, t*depthFactor b ≤ c.stock i) :
    ∃ w, Run G x w y ∧ w.length ≤ lengthBound b t := by
  have h₁ : Walk G x.pc u x.pc := by simpa only [ha] using hx.walk
  have h₂ : Walk G y.pc v y.pc := by simpa only [hc'] using hy.walk
  have he' := end_sum hu hv' he
  have h₃ := he'.trans (Nat.mul_le_mul_left t (show 2*endFactor b + b ≤ markFactor b by
    unfold markFactor; omega))
  obtain ⟨m,hm,hm'⟩ := charge hc h₁ h₂ hT.1 t (n := n) (fun i => h₃.trans (hn i))
  have h₄ (i) := (hm i).trans (hk i)
  have heq (i) : (c.stock i : ℤ) = a.stock i + (t : ℤ)*effect T i +
      volume C m i + effect W i := by
    have hbal := h i
    rw [hm'] at hbal
    rw [hx.effect_eq]
    have := hy.effect_eq i
    omega
  have hgr (i) : Floor G a i ∨
      reserve b t T W C m ≤ min (a.stock i) (c.stock i) := by
    by_cases hi : i ∈ S
    · exact .inr ((reserve_le ht hs he hw' h₄).trans (le_min (hx' i hi) (hy' i hi)))
    · exact .inl ((hf i hi).next hx)
  obtain ⟨w,hr,hl⟩ := guarded_visit G a c T W C m t b ht
    (by rw [ha];exact hT) (by rw [ha,hc'];exact hw) hc.simple hv heq hgr
  refine ⟨_,(hx.append hr).append hy,?_⟩
  rw [List.length_append,List.length_append,hl,lengthBound]
  have := total_le hs h₄
  omega

theorem realization : Realization := by
  intro d I _ G x y S A B C T W b t n ht hv hc hs hT he hw hw' hA hB hx hy m ma mb hn hk h
  obtain ⟨a,ha,ha',ha''⟩ := hA.execute hv ht hx ma
  obtain ⟨c,hr,hc',hc''⟩ := hB.execute (Travel.reverse_update hv) ht hy mb
  have hy' := hr.reverse
  rw [back_back] at hy'
  exact connect hc hv hT he hw hw' hs ht h hn hk hx.1 ha hy' ha' hc'
    (hA.length ht) (by rw [back_length];exact hB.length ht) ha'' hc''

end VASS.Ordinary.Raw
