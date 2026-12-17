import Proofs.Upper.ReleaseCuts.First

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}
variable {F U S : Finset (Fin d)} {D T K : ℕ} {y : Row d} {e : Arc d}
variable {P : Portion d} {ps : List (Portion d)}

namespace Portion

def growth (d L V : ℕ) := Heights.cost d L V + V + 1

theorem growth_pos (d L V : ℕ) : 0 < growth d L V := Nat.succ_pos _

theorem increase : (1+A) * Heights.cost d L V + V + 1 ≤ (1+A) * growth d L V := by
  unfold growth
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ (by omega))) (by omega)

theorem next_bound (hv : BoundUpdates G V) (hw : Walk G p w q)
    (hx : Legal W x w) (hc : StrictCover G W p w)
    (bound : ∀ {u r}, Walk G p u r → Legal W x u → ¬StrictCover G W p u → Travel.Below W x u B) :
    ∃ u v t r U, w = u ++ t ∧ Walk G r t q ∧ U ⊂ W ∧
      Valid ⟨p,r,x,u,W,U,v⟩ G (B+V) := by
  obtain ⟨u,e,t,r,v,rfl,hp,ht,hn,⟨z,hz⟩,he,hg⟩ := first_cover hw hc
  let U := W.filter fun i => effect v i = 0
  have hs : U ⊂ W := by
    refine ⟨Finset.filter_subset ..,fun h => ?_⟩
    obtain ⟨i,hi,hg⟩ := hg.2
    exact hg.ne' (Finset.mem_filter.mp (h hi)).2
  have h₀ := (legal_cut hx).1
  have hu := (legal_cut h₀).1
  obtain ⟨_,h₁,h₂⟩ := hp.cut
  have hB := bound h₁ hu hn
  refine ⟨u++[e],v,t,r,U,rfl,ht,hs,hp,h₀,?_,hs.1,⟨z,hz⟩,he,?_,?_,?_⟩
  · exact hB.single (hv e (h₂.subset (by simp)))
  · change Legal W (x + effect (u++[e])) v
    rw [hz] at h₀ ⊢
    exact safe_suffix h₀ hg.1
  · exact fun _ hi => (Finset.mem_filter.mp hi).2
  · intro i hi
    obtain ⟨hW,hU⟩ := Finset.mem_sdiff.mp hi
    exact lt_of_le_of_ne (hg.1 i hW) fun h => hU (Finset.mem_filter.mpr ⟨hW,h.symm⟩)

theorem next (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (hr : rankOn (cycleSpace G) W ≤ 2) (hw : Walk G p w q)
    (hx : Legal W x w) (ha : ∀ i ∈ W, x i ≤ A) (hc : StrictCover G W p w) :
    ∃ u v t r U, w = u ++ t ∧ Walk G r t q ∧ U ⊂ W ∧
      Valid ⟨p,r,x,u,W,U,v⟩ G ((1+A)*Heights.cost d L V+V) := by
  exact next_bound hv hw hx hc fun h₁ hu hn => Heights.bound hl hv hr h₁ hu ha hn

theorem last (hw : Walk G p w q) (hx : Legal W x w) (hb : Travel.Below W x w B) :
    Valid ⟨p,q,x,w,W,W,[]⟩ G B := by
  refine ⟨hw,hx,hb,Finset.Subset.refl W,⟨w,(List.append_nil _).symm⟩,.nil _,?_,?_,by simp⟩
  · intro u v h i hi
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp h.symm
    simp only [effect_nil,add_zero]
    exact hx.finish i hi
  · exact fun _ _ => effect_nil _

theorem Valid.grow (h : Valid P G B) (hle : B ≤ K) : Valid P G K :=
  {h with bound := h.bound.mono (Finset.Subset.refl _) hle}

end Portion
end VASS.Ordinary.Raw.Terminal
