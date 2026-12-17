import Proofs.Upper.Unscanned.Price

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Finset

variable {d D p q L M B X : ℕ} {G w u v : List (Arc d)} {x y : Config d}
    {J U : Finset (Fin d)} {f : Fin d → ℕ}

def accessSize (d L : ℕ) :=
  shortSize d L L (L*(Access.reserve L + gainBound d L))

def setupCost (d L : ℕ) :=
  accessSize d L + Access.reserve L + gainBound d L + blockCost d L

theorem allowance_le (hl : G.length ≤ L) (hd : d ≤ L) (hp : 0 < D) (he : D ≤ L) :
    Access.extra (Depth.controls G).card d D ≤ Access.reserve L := by
  have hc := (Depth.control_count G).trans (Nat.mul_le_mul_left 2 hl)
  have h : D^d ≤ L^L :=
    (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (hp.trans_le he) hd)
  exact Nat.add_le_add hc (Nat.mul_le_mul ((Nat.sub_le ..).trans he)
    (Nat.add_le_add (Nat.mul_le_mul hc h) hc))

theorem short_access (hw : Run G x w y) (hr : ReachControl G y.pc x.pc)
    (hl : G.length ≤ L) (hd : d ≤ L) (hv : BoundUpdates G L) (hp : 0 < D) (he : D ≤ L)
    (hh : ∀ i ∈ J, Reaches (stocks x) w i (accessSize d L)) :
    ∃ u, Walk G x.pc u x.pc ∧ u.length ≤ accessSize d L + Access.reserve L ∧
      Legal J (stocks x) u ∧ Access.Neutral D u ∧ ∀ i ∈ J,
        (L*gainBound d L : ℕ) ≤ stocks x i + effect u i := by
  obtain ⟨v,hv',hm,hs,hg⟩ := deep hw.walk hl hv (actual hw (fun _ _ => rfl)) hh
  have hq : ∀ a ∈ G, a.src ∈ Depth.controls G :=
    fun _ h => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem h))
  obtain ⟨u,hu,hm',hn⟩ := Access.return_word hq hp hv' hr
  have hun := hm'.trans (allowance_le hl hd hp he)
  refine ⟨v++u,hv'.append hu,?_,hs.append (Legal.by_length hu.subset hv ?_),hn,fun i hi => ?_⟩
  · rw [List.length_append];exact Nat.add_le_add hm hun
  · intro i hi
    exact (Int.ofNat_le.mpr (Nat.mul_le_mul_left L (hun.trans (Nat.le_add_right ..)))).trans
      (hg i hi)
  · have hf := (effect_bound hu.subset i L (fun _ ha => hv _ ha i)).trans
      (Nat.mul_le_mul_right _ hun)
    have h := hg i hi
    rw [mul_add] at h
    rw [mul_comm (Access.reserve L)] at hf
    rw [effect_append]
    omega

theorem setup_end (hw : Run G x w y) (hg : Linked G x.pc) (hr : ReachControl G y.pc x.pc)
    (hl : G.length ≤ L) (hd : d ≤ L) (hv : BoundUpdates G L) (hp : 0 < D) (he : D ≤ L)
    (hb : setupCost d L ≤ B) (J : Finset (Fin d)) :
    (∃ i ∈ J, Limited G x w i B) ∨ ∃ u, OpenEnd G J x w u B D := by
  unfold setupCost at hb
  by_cases hh : ∀ i ∈ J, Reaches (stocks x) w i (accessSize d L)
  · obtain ⟨u,hu,hu',ha,hm,hr'⟩ := short_access hw hr hl hd hv hp he hh
    right
    refine ⟨u,hu,by omega,ha,hm,fun U X hj hx => ?_⟩
    rcases gain_or_price hw hg hl hv hx (show blockCost d L ≤ B by omega) with h|⟨g,hg',hL,h'⟩
    · exact .inl h
    · refine .inr ⟨g,⟨hu,hg',by dsimp;omega,by dsimp;omega,hj,h'⟩,?_⟩
      apply Legal.by_length hg'.subset hv
      intro i hi
      exact (Int.ofNat_le.mpr (Nat.mul_le_mul_left L hL)).trans (hr' i (hj hi))
  · push Not at hh
    obtain ⟨i,hi,h⟩ := hh
    left
    refine ⟨i,hi,fun u v z e hu => ?_⟩
    by_contra! hz
    apply h
    refine ⟨u,v,e,?_⟩
    rw [stocks,← hu.effect_eq]
    omega

end VASS.Ordinary.Raw.Terminal
