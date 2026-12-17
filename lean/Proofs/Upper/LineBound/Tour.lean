import Proofs.Upper.Multiple.Theorem

/-! Close the base by a simple return when building an independent
multiple. The multiple is rooted at the original entrance. The
return is never added to the prescribed displacement. -/

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

theorem from_tour {D R : ℕ} {A C : ℤ}
    (hl : G.length ≤ L) (ha : Walk G p W p) (hbase : a ⊆ W) (hp : Walk G p a q) (hm : W.length ≤ L)
    (hc : Batch G a L cs) (he : cs.Perm (u::v::ds))
    (hd : 0 < D) (hd' : D ≤ R) (hA : A.natAbs ≤ R) (hC : C.natAbs ≤ R)
    (hr : ∀ i, (D : ℤ) * effect W i = A * effect u i + C * effect v i)
    (h₁ : R+1 ≤ B) (h₂ : wordSize L R ≤ B) : Multiple G a q B cs := by
  have hs : W ⊆ copies W D := by
    cases D with
    | zero => contradiction
    | succ n => rw [copies_succ];exact fun _ h => List.mem_append_left _ h
  have hi : Usable G a (revised u v ds R A C) :=
    Usable.mono hc.2 ((revised.subset ..).trans he.symm.subset)
  obtain ⟨t,ht,_,hlen,heff⟩ := realize (ha.copies D) (hbase.trans hs) hi
  refine ⟨R+1,t,Nat.succ_pos _,h₁,⟨p,hp.start,ht⟩,?_,?_⟩
  · have hds := he.length_eq.symm.trans_le hc.1
    rw [List.length_cons,List.length_cons] at hds
    rw [hlen,copies_length]
    apply le_trans _ h₂
    exact Nat.add_le_add (Nat.mul_le_mul hd' hm)
      ((hi.length hl).trans (Nat.mul_le_mul_right _ (revised.length hA hC (by omega))))
  · intro i
    rw [heff,effect_perm he.flatten,revised.effect_eq hA hC hr]

theorem independent_path (hl : G.length ≤ L) (hv : BoundUpdates G L) (hg : cycleRank G ≤ 2)
    (ha : Walk G p W p) (hbase : a ⊆ W) (hp : Walk G p a q) (hm : W.length ≤ L) (hc : Batch G a L cs)
    (hu : u ∈ cs) (hi : effect u i ≠ 0)
    (he : area i j (effect u) (effect cs.flatten) ≠ 0)
    (h₁ : detSize (L*L)+1 ≤ B) (h₂ : wordSize L (detSize (L*L)) ≤ B) :
    Multiple G a q B cs := by
  obtain ⟨v,hv',hne⟩ := pick_independent he
  have hne' : v ≠ u := by
    rintro rfl
    exact hne (by unfold area;ring)
  have hcut := (List.perm_cons_erase hu).trans
    (.cons _ (List.perm_cons_erase ((List.mem_erase_of_ne hne').mpr hv')))
  have h₃ := (hc.2 u hu).1
  have h₄ := (hc.2 v hv').1
  obtain ⟨r,hu'⟩ := h₃.1
  obtain ⟨s,hw⟩ := h₄.1
  have hb (l) := (effect_bound ha.subset l L (fun _ h => hv _ h _)).trans
    (Nat.mul_le_mul_right _ hm)
  obtain ⟨D,A,C,hd,hd',hA,hC,hr⟩ := relation hg ⟨u,h₃,hi⟩ (closed_space hu')
    (closed_space hw) (closed_space ha) hne (h₃.size hl hv) (h₄.size hl hv) hb
  exact from_tour hl ha hbase hp hm hc hcut hd hd' hA hC hr h₁ h₂

theorem path_multiple (hl : G.length ≤ L) (hv : BoundUpdates G L) (hg : cycleRank G ≤ 2)
    (ha : Walk G p a q) (hr : ReachControl G q p) (hm : a.length+G.length ≤ L)
    (hc : Batch G a L cs) (ht : major L ≤ B) : Multiple G a q B cs := by
  unfold major at ht
  by_cases h : ∀ i, effect cs.flatten i = 0
  · exact ⟨1,[],Nat.zero_lt_one,by omega,⟨p,ha.start,.nil _⟩,Nat.zero_le _,fun i => by simp [h]⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨u,hu,hs⟩ := pick hi
  by_cases he : ∀ j, area i j (effect u) (effect cs.flatten) = 0
  · exact collinear hl hv hc hu hs he (by omega) (by omega)
  push Not at he
  obtain ⟨j,hj⟩ := he
  obtain ⟨v,hv',hL⟩ := hr.simple
  exact independent_path hl hv hg (ha.append hv') (fun _ h => List.mem_append_left _ h)
    ha (by rw [List.length_append];omega) hc hu (by unfold sameSign at hs;omega)
    hj (by omega) (by omega)

end VASS.Ordinary.Raw.Plane
