import Statements.RecoverBlocks
import Proofs.Upper.RecoverBlocks.Split

namespace VASS.Ordinary.Travel

open Linear Linear.Ordered

variable {d n p q K E L M B V T N : ℕ} {G w b : List (Arc d)}
  {W F : Finset (Fin d)} {x : Row d} {v : Stock d} {P : Pool d n}
variable {R A : ℕ} {r u t : List (Arc d)} {cs ds : List (List (Arc d))}

namespace Reclaim

theorem recover (hw : Walk G p w q) (hl : G.length ≤ L)
    (hv : BoundUpdates G V) (hm : ∀ i ∈ W, (effect w i).natAbs ≤ R) :
    ∃ r bs, w.Perm (r++List.flatten bs) ∧ r.length ≤ residual d L V R ∧
      ∀ b ∈ bs, Block G W (blockSize d L V) b := by
  obtain ⟨t,cs,ht,hs,hc,hp⟩ := cycle_erasure G w p q hw
  have hlen := (ht.length_le (List.nodup_append.mp hs).1).trans hl
  have hb (i) (hi : i ∈ W) : (effect cs.flatten i).natAbs ≤ R+L*V := by
    have h₁ := hm i hi
    rw [effect_perm hp,effect_append] at h₁
    have h₂ := (effect_bound ht.subset i V (fun _ h => hv _ h i)).trans
      (Nat.mul_le_mul_right _ hlen)
    omega
  obtain ⟨u,v,he,hu,hv'⟩ := neutral hc hl hv hb
  have hh := List.append_subset.mp he.symm.subset
  have h₁ (c) (h : c ∈ u) := hc c (hh.1 h)
  have h₂ (c) (h : c ∈ v) := hc c (hh.2 h)
  obtain ⟨bs,hb,hg⟩ := partition h₂ hl hv hv'
  have hu' := (length_flatten (fun c h => (h₁ c h).length_le.trans hl)).trans
    (Nat.mul_le_mul_right _ hu)
  refine ⟨t++u.flatten,bs,?_,by rw [List.length_append];exact Nat.add_le_add hlen hu',hg⟩
  have h := he.flatten
  rw [List.flatten_append] at h
  rw [List.append_assoc]
  exact hp.trans ((List.Perm.refl t).append
    (h.trans ((List.Perm.refl u.flatten).append hb)))

end Reclaim

theorem recover_blocks : RecoverBlocks := by
  intro d G W p q w L V R hl hv hw hm
  exact Reclaim.recover hw hl hv hm

end VASS.Ordinary.Travel
