import Proofs.Upper.Line.Guards
import Proofs.Upper.Line.Shallow

namespace VASS.Ordinary.Raw.Line

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c a h : List (Arc d)} {cs : List (List (Arc d))}

open Travel

theorem follow (hs : shape G p q B u c v) (n : ℕ) :
    Walk G p (u ++ copies c n ++ v) q := by
  obtain ⟨_,r,hu,hc,hv⟩ := hs
  exact (hu.append (hc.copies _)).append hv

theorem exact_shape (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hg : Thin G) (hw : Walk G p w q) (hr : ReachControl G q p) :
    ∃ u c v n, shape G p q (fixed L) u c v ∧ effect (u ++ copies c n ++ v) = effect w := by
  by_cases h : ∃ i, ¬Silent G i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨u,c,v,n,hs,he⟩ := compress hl hv hw i le_rfl
    exact ⟨u,c,v,n,hs,hg.same hi hr (follow hs n) hw he⟩
  push Not at h
  obtain ⟨u,hu,he⟩ := ReachControl.simple (G := G) (p := p) (q := q) ⟨w,hw⟩
  refine ⟨u,[],[],0,⟨?_,q,hu,.nil _,.nil _⟩,?_⟩
  · simpa using he.trans (hl.trans (show L ≤ fixed L from Nat.le_add_left ..))
  · obtain ⟨r,hr⟩ := hr
    simp only [copies_zero,List.append_nil]
    funext j
    have h₁ := (hu.append hr).inactive (h j)
    have h₂ := (hw.append hr).inactive (h j)
    rw [effect_append] at h₁ h₂
    omega

theorem inside_run (hs : shape G x.pc y.pc B u c v) (hv : BoundUpdates G L)
    (he : ∀ i, stocks y i = stocks x i + effect (u ++ copies c n ++ v) i)
    (hx : Inside G (L*B) x) (hy : Inside G (L*B) y)
    (hf : ∀ i, Silent G i → Floor G x i) : Run G x (u ++ copies c n ++ v) y := by
  have hw := follow hs n
  apply run_of hw he
  intro a b h i hi
  by_cases hh : Silent G i
  · rw [h] at hw
    obtain ⟨_,ha,_⟩ := hw.cut
    exact hf i hh _ _ ha
  obtain ⟨hl,r,hu,hc,hv'⟩ := hs
  have hx' : Legal {i} (stocks x) (u ++ c) := by
    apply Legal.by_length (hu.append hc).subset hv
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact Int.ofNat_le.mpr ((Nat.mul_le_mul_left L
      (show (u ++ c).length ≤ B by rw [List.length_append];omega)).trans (hx _ hh))
  have hy' : Legal {i} (stocks y) (back v ++ back c) := by
    apply Legal.by_length (hv'.reverse.append hc.reverse).subset (reverse_update hv)
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact Int.ofNat_le.mpr ((Nat.mul_le_mul_left L
      (show (back v ++ back c).length ≤ B by simp only [List.length_append,back_length];omega)).trans
        (hy _ hh))
  exact interpolate hx' hy' he a b h i (Finset.mem_singleton_self _)

theorem middle (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hg : Thin G) (hw : Run G x w y) (hr : ReachControl G y.pc x.pc)
    (hx : Inside G (L*fixed L) x) (hy : Inside G (L*fixed L) y)
    (hf : ∀ i, Silent G i → Floor G x i) :
    ∃ u c v n, shape G x.pc y.pc (fixed L) u c v ∧ Run G x (u ++ copies c n ++ v) y := by
  obtain ⟨u,c,v,n,hs,he⟩ := exact_shape hl hv hg hw.walk hr
  exact ⟨u,c,v,n,hs,inside_run hs hv (fun i => by rw [he];exact hw.effect_eq i) hx hy hf⟩

end VASS.Ordinary.Raw.Line
