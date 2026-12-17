import Proofs.Upper.Room.Add

namespace VASS.Ordinary.Raw.Reward.Space

open Rounding Journey Travel
variable {d m L M N B D E F K T X H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {S U : Finset (Fin d)} {σ : ℤ}
    {C : Fin m → List (Arc d)} {n : Fin m → ℕ}

theorem bounded (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (h : ∃ cs, Supply G x.pc ∅ U cs) :
    ∃ g, Walk G x.pc g x.pc ∧ g.length ≤ gainBound d L ∧ ∀ i ∈ U, 1 ≤ effect g i := by
  have hn := native_graphs G L L hl hv
  obtain ⟨cs,hc,hb⟩ := product_gain _ _ _ _ _ _ hn h
  let N := nativeSize d L L
  let A := connections L L N
  have ha : connections L L cs.length ≤ A :=
    Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans hb)
  obtain ⟨g,ht,_⟩ := single_round hl hv hc.1 (A+1)
  refine ⟨g,ht.walk,(length_effort _).trans (ht.price.trans ?_),fun i hi => ?_⟩
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ ((hn.effort hc).trans
      (Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans hb)))) ha
  · have := ht.gain (hc.2 i hi)
    omega

theorem port (hw : Run G x w y) (hg : Linked G x.pc) (hr : ReachControl G y.pc x.pc)
    (hl : G.length ≤ L) (hv : BoundUpdates G L) (hf : ∀ i ∉ S, Floor G x i)
    (hc : Walk G q c q) (hc' : c.length ≤ L) (hi : 1 ≤ effect c j)
    (hy : ∀ i ∈ S, i ≠ j → height L T ≤ max (x.stock i) (y.stock i))
    (hb : provision d L ≤ B) :
    (∃ i ∈ S, Limited G x w i B) ∨ Port G S x B T := by
  let U := S.filter fun i => x.stock i < T
  have hu : U ⊆ S := Finset.filter_subset _ _
  have he (i) (hi : i ∈ U) : x.stock i ≤ T := (Finset.mem_filter.mp hi).2.le
  unfold provision at hb
  obtain ⟨g,hg',hL,hg''⟩ := bounded hl hv (source hw hg hl hv hc hc' hi he
    fun i h => hy i (hu h))
  by_cases hh : ∀ i ∈ S, Reaches (stocks x) w i (peak d L)
  · right
    obtain ⟨u,hu',huL,ha,hk⟩ := access hw hr hl hv hh
    refine ⟨⟨u,g,U⟩,⟨hu',hg',by dsimp;omega,by dsimp;omega,hu,hg''⟩,⟨hf,ha,?_⟩,?_⟩
    · apply Legal.by_length hg'.subset hv
      intro i hi
      exact (Int.ofNat_le.mpr (Nat.mul_le_mul_left L hL)).trans (hk i (hu hi))
    · intro i hi h
      exact le_of_not_gt (fun e => h (Finset.mem_filter.mpr ⟨hi,e⟩))
  · push Not at hh
    obtain ⟨i,hi,h⟩ := hh
    left
    refine ⟨i,hi,fun u v z e hu => ?_⟩
    have h' : z.stock i < peak d L := by
      by_contra! hs
      apply h
      refine ⟨u,v,e,?_⟩
      rw [stocks,← hu.effect_eq]
      exact_mod_cast hs
    exact h'.le.trans (by omega)

end VASS.Ordinary.Raw.Reward.Space
