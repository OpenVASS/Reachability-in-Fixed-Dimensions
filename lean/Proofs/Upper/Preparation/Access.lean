import Proofs.Upper.Preparation.Gain
import Proofs.Upper.Return.Short

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

open Travel
variable {L D X B V : ℕ} {U : Finset (Fin d)} {i : Fin d}

def peak (d L : ℕ) := shortSize d L L (L*(L+gainBound d L))

theorem access (hw : Run G x w y) (hr : ReachControl G y.pc x.pc)
    (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hh : ∀ i ∈ S, Reaches (stocks x) w i (peak d L)) :
    ∃ u, Walk G x.pc u x.pc ∧ u.length ≤ peak d L + L ∧
      Legal S (stocks x) u ∧ ∀ i ∈ S,
        (L*gainBound d L : ℕ) ≤ stocks x i + effect u i := by
  obtain ⟨v,hv',hm,hs,hd⟩ := deep hw.walk hl hv (actual hw (fun _ _ => rfl)) hh
  obtain ⟨r,hr',hb⟩ := hr.simple
  have hb' := hb.trans hl
  have hc (i) (hi : i ∈ S) := hd i hi
  refine ⟨_,hv'.append hr',?_,hs.append (Legal.by_length hr'.subset hv ?_),fun i hi => ?_⟩
  · rw [List.length_append];exact Nat.add_le_add hm hb'
  · intro i hi
    exact (Int.ofNat_le.mpr (Nat.mul_le_mul_left L (hb'.trans (Nat.le_add_right ..)))).trans
      (hd i hi)
  · have hf := (effect_bound hr'.subset i L (fun _ ha => hv _ ha i)).trans
      (Nat.mul_le_mul_right _ hb')
    have := hc i hi
    rw [mul_add L L] at this
    rw [effect_append]
    omega

def provision (d L : ℕ) := peak d L + L + gainBound d L + obstruction d L

theorem prepare (hw : Run G x w y) (hg : Linked G x.pc) (hr : ReachControl G y.pc x.pc)
    (hl : G.length ≤ L) (hv : BoundUpdates G L) (hf : ∀ i ∉ S, Floor G x i)
    (X : ℕ) (hb : provision d L ≤ B) :
    (∃ i ∈ S, Limited G x w i ((X+1)*B)) ∨ Port G S x B X := by
  let U := S.filter fun i => x.stock i < X
  have hu : U ⊆ S := Finset.filter_subset _ _
  have he (i) (hi : i ∈ U) : x.stock i ≤ X := (Finset.mem_filter.mp hi).2.le
  unfold provision at hb
  rcases gain_or_limit hw hg hl hv he with ⟨i,hi,h⟩ | ⟨g,hg',hL,hg''⟩
  · exact .inl ⟨i,hu hi,fun _ _ _ e h' => (h _ _ _ e h').trans (Nat.mul_le_mul_left _ (by omega))⟩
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
    exact h'.le.trans ((show peak d L ≤ B by omega).trans (Nat.le_mul_of_pos_left _ (by omega)))

end VASS.Ordinary.Raw
