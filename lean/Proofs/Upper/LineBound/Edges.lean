import Proofs.Upper.Line.Theorem

namespace VASS.Ordinary.Raw.Line

open Rounding Journey Linear Linear.Ordered Linear.Grouping
variable {d p q r s b t L T B Q : ℕ} {G H W R w u v a c f g : List (Arc d)}
    {x y z : Config d} {i : Fin d} {e : Arc d}

abbrev Keys (d : ℕ) := Finset (ℕ × Fin d × ℕ)

def Low (G : List (Arc d)) (x : Config d) (w : List (Arc d)) (S : Keys d) :=
  ∀ u v z, w = u++v → v ≠ [] → Run G x u z →
    ∃ i, ¬ Silent G i ∧ (z.pc,i,z.stock i) ∈ S

/-- Only the repeated control itself needs a return path. -/
theorem shorten {S : Keys d} (hg : Thin G) (hw : Run G x w y) (hh : Low G x w S) :
    ∃ v, Run G x v y ∧ v.length ≤ S.card := by
  generalize heq : w.length = n
  induction n using Nat.strong_induction_on generalizing S x w
  rename_i n ih
  cases hw with
  | nil => exact ⟨[],.nil _,Nat.zero_le _⟩
  | @cons x z y e w he hf hw =>
    obtain ⟨i,hi,hx⟩ := hh [] _ x rfl (List.cons_ne_nil _ _) (.nil _)
    by_cases hm : ∃ u v a, w = u ++ v ∧ Run G z u a ∧ x.pc = a.pc ∧ x.stock i = a.stock i
    · obtain ⟨u,v,a,rfl,hu,hp,h⟩ := hm
      have ha := hg.config hi (x := x) (y := x) ⟨[],.nil _⟩ (.nil _) (.cons he hf hu) hp h
      have hb : Low G a v S := by
        rintro f g b rfl h' hb
        exact hh (e::u++f) g b (by simp) h' (.cons he hf (hu.append hb))
      obtain rfl := ha
      exact ih v.length (by simp at heq;omega) (hw.cut_unique hu) hb rfl
    · have hb : Low G z w (S.erase (x.pc,i,x.stock i)) := by
        intro u v a h hn ha
        obtain ⟨j,hj,hj'⟩ := hh (e::u) v a (by simp [h]) hn (.cons he hf ha)
        refine ⟨j,hj,Finset.mem_erase.mpr ⟨?_,hj'⟩⟩
        intro eq
        simp only [Prod.mk.injEq] at eq
        obtain ⟨hp,rfl,hs⟩ := eq
        exact hm ⟨_,_,_,h,ha,hp.symm,hs.symm⟩
      obtain ⟨v,hv,hl⟩ := ih w.length (by simp at heq;omega) hw hb rfl
      exact ⟨e::v,.cons he hf hv,(Nat.succ_le_succ hl).trans (Finset.card_erase_add_one hx).le⟩

theorem approach_any (hg : Thin G) (hw : Run G x w y) (B : ℕ) :
    ∃ u v z, Run G x u z ∧ u.length ≤ G.length*(d*B) ∧ Run G z v y ∧
      (Inside G B z ∨ z = y) := by
  let Q := (G.map Arc.src).toFinset
  let S := Q ×ˢ ((Finset.univ : Finset (Fin d)) ×ˢ Finset.range B)
  have hh : ∃ u v z, Run G x u z ∧ Low G x u S ∧ Run G z v y ∧
      (Inside G B z ∨ z = y) := by
    induction hw with
    | nil =>
      exact ⟨[],[],_,.nil _,fun u v _ h hn _ => False.elim
        (hn (List.append_eq_nil_iff.mp h.symm).2),.nil _,.inr rfl⟩
    | @cons x z y e w he hf hw ih =>
      by_cases hx : Inside G B x
      · exact ⟨[],_,_,.nil _,fun u v _ h hn _ => False.elim
          (hn (List.append_eq_nil_iff.mp h.symm).2),.cons he hf hw,.inl hx⟩
      obtain ⟨u,v,a,hu,hs,hv,ha⟩ := ih
      refine ⟨e::u,v,a,.cons he hf hu,?_,hv,ha⟩
      intro f g b eq hn hb
      cases f with
      | nil =>
        cases hb
        unfold Inside at hx
        push Not at hx
        obtain ⟨i,hi,hm⟩ := hx
        exact ⟨i,hi,Finset.mem_product.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,he,hf.1.symm⟩),
            Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr hm⟩⟩⟩
      | cons a f =>
        obtain ⟨rfl,hu'⟩ := List.cons.inj eq
        exact hs f g b hu' hn (hb.cut_unique (Run.single he hf))
  obtain ⟨u,v,z,hu,hs,hv,hz⟩ := hh
  obtain ⟨u',hu',hl⟩ := shorten hg hu hs
  refine ⟨u',v,z,hu',hl.trans ?_,hv,hz⟩
  simp only [S,Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (by simpa using List.toFinset_card_le (G.map Arc.src))

end VASS.Ordinary.Raw.Line
