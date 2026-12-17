import Proofs.Upper.Return.Actual
import Proofs.Upper.Depth.Both

namespace VASS.Ordinary.Travel

variable {d p q V L A M B : ℕ} {G H w u v : List (Arc d)} {S F U : Finset (Fin d)}
    {x : Row d} {D : Lift d} {z y : Config d}

theorem short_mono {K : ℕ} (hl : L ≤ K) : shortSize d L V A ≤ shortSize d K V A :=
  Nat.pow_le_pow_left (by omega) _

theorem depth_bound (hl : G.length ≤ L) (S : Finset (Fin d)) (V A : ℕ) :
    max (Depth.length (Depth.controls G).card V A S.card)
      (Depth.peak (Depth.controls G).card V A S.card) ≤ shortSize d L V A := by
  have hc := Depth.control_count G
  have hd : S.card ≤ d := by simpa using Finset.card_le_univ S
  apply (Depth.polynomial ..).trans
  apply (Nat.pow_le_pow_left (by omega : (Depth.controls G).card + V + A + 3 ≤
    2*L+V+A+3) _).trans
  exact Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hd 3) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hd))))

theorem deep (hw : Walk G p w q) (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (hg : Legal S x w) (hh : ∀ i ∈ S, Reaches x w i (shortSize d L V A)) :
    ∃ u, Walk G p u q ∧ u.length ≤ shortSize d L V A ∧ Legal S x u ∧
      ∀ i ∈ S, (A : ℤ) ≤ x i + effect u i := by
  let k := Depth.length (Depth.controls G).card V A S.card
  obtain ⟨z,y,hz,hy,hr,hi,hf⟩ := paid hw hv hg (A+V*k)
  have hb : Depth.DataBound G (Depth.controls G) V := by
    intro a ha
    exact ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem ha)),hv a ha⟩
  obtain ⟨hl',hp'⟩ := max_le_iff.mp (depth_bound hl S V A)
  have hp : Depth.Separate G z w S (Depth.peak (Depth.controls G).card V A S.card) := by
    intro i ha
    obtain ⟨u,v,he,hh⟩ := hh i ha
    rw [he] at hr
    obtain ⟨b,hu,_⟩ := hr.cut
    refine ⟨u,v,b,he,hu,hp'.trans ?_⟩
    rw [← hi _ ha,stocks,← hu.effect_eq] at hh
    exact_mod_cast hh
  obtain ⟨u,b,hu,he,hn,ht⟩ := Depth.common hb _ S rfl hr hp (x' := z) rfl hf
  refine ⟨u,by rw [← hz,← hy,← he];exact hu.walk,hn.trans hl',actual hu hi,?_⟩
  intro i ha
  rw [← hi _ ha,stocks,← hu.effect_eq]
  exact_mod_cast ht i

theorem reverse_update (hv : BoundUpdates G V) : BoundUpdates (back G) V := by
  intro a ha i
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  simpa [Arc.reverse] using hv b (List.mem_reverse.mp hb) i

theorem reversed (hz : Restores S w) (hl : Legal S x w) : Legal S x (back w) :=
  hl.reverse.increase fun i hi => by rw [Pi.add_apply,hz _ hi,add_zero]

theorem reverse_hit {i : Fin d} (hz : effect w i = 0) (hh : Reaches x w i B) :
    Reaches x (back w) i B := by
  obtain ⟨u,v,rfl,h⟩ := hh
  rw [effect_append] at hz
  exact ⟨_,_,back_append ..,by rw [effect_back];omega⟩

end VASS.Ordinary.Travel
