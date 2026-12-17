import Proofs.Upper.RunScan.Readings

namespace VASS.Ordinary.Raw.Terminal

open Travel

variable {d l a b n m h s p q L B M D H U : ℕ} {G w u v t : List (Arc d)}
  {x y z : Config d} {J V W : Finset (Fin d)} {R : ℕ → ℕ}


namespace Chunk

theorem separate (hr : StrictMono R) (hw : Run G x w y) (hv : BoundUpdates G L)
    (ha : a + Scan.width d (n + W.card) ≤ b)
    (hx : ∀ i ∈ W, x.stock i ≤ R a)
    (hh : ∃ i ∈ W, Reaches (fun i => x.stock i) w i (R b))
    (he : ∀ i ∈ W, Before (fun i => x.stock i) w i (R b)) :
    ∃ l h, ∃ V : Finset (Fin d), WindowLeft d a b (n+V.card) l h ∧
      Good ⟨x,y,w,W,V⟩ G (R l) (R h) (R b+L) := by
  classical
  obtain ⟨i,hi,hit⟩ := hh
  have hl : a < b := by have := Scan.width_pos d (n+W.card);omega
  have hp := Finset.card_pos.mpr (show W.Nonempty from ⟨i,hi⟩)
  let m := n+W.card-1
  have hm : m+1 = n+W.card := by omega
  have he' : a + Scan.width (Fintype.card (Fin d)) (m+1) ≤ b := by simpa [hm] using ha
  obtain ⟨l,h,e₁,e₂,e₃,hg⟩ := Scan.gap_step hr.monotone (readings x w) he'
  rw [Fintype.card_fin] at e₂
  have eh : l < b := by omega
  let V := W.filter fun j => ∀ z ∈ readings x w, z j ≤ R l
  have small (j) (hj : j ∈ V) : Limited G x w j (R l) := limited (Finset.mem_filter.mp hj).2
  have contradiction (hx : Limited G x w i (R l)) : False := by
    obtain ⟨u,v,rfl,hz⟩ := hit
    obtain ⟨z,hu,_⟩ := hw.cut
    change (R b : ℤ) ≤ x.stock i + effect u i at hz
    rw [← hu.effect_eq] at hz
    exact (hr eh).not_ge ((Int.ofNat_le.mp hz).trans (hx _ _ _ rfl hu))
  have hsub : V ⊂ W := ⟨Finset.filter_subset ..,fun h => contradiction (small i (h hi))⟩
  have heq : w ≠ [] := by
    rintro rfl
    obtain ⟨u,v,h,hz⟩ := hit
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
    have ht := (hx i hi).trans_lt (hr hl)
    simp at hz
    omega
  refine ⟨l,h,V,⟨e₁,e₃,?_⟩,hw,heq,hsub,fun j hj => (hx j hj).trans (hr.monotone e₁),
    ?_,fun j hj => limit (he j hj) ((hx j hj).trans (hr hl).le) hv,small⟩
  · have hlt := Finset.card_lt_card hsub
    have hs := Scan.width_mono d (show n+V.card ≤ m by omega)
    omega
  · intro j hj
    obtain ⟨hw',hn⟩ : j ∈ W ∧ j ∉ V := Finset.mem_sdiff.mp hj
    exact reaches hw ((hg j).resolve_left fun h => hn (Finset.mem_filter.mpr ⟨hw',h⟩))

end Chunk
end VASS.Ordinary.Raw.Terminal
