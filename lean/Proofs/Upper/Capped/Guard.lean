import Proofs.Upper.Capped.Transfer

/-! Translate the old reading by minus B. A *full* signed store
then enforces [0, 2*B] on new walks and does not destroy the native
invariant. The initial and final readings themselves are exact. -/

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {N O W : ℕ}


theorem stored_guard : StoredGuard := by
  intro d G p q B H S I x b w i h hi hn hb
  let P := Store.product G (Eliminate.unit i) B
  let c := x i - B
  let r := Store.pack B p c
  let s := Store.pack B q (c + effect w i)
  have hf : FitsStore B i c w := by
    intro a b e
    have := hb a b e i (Finset.mem_singleton_self i)
    have := h.legal a b e i hi
    unfold c
    omega
  have hc : c.natAbs ≤ B := by simpa using hf [] w rfl
  have hq := hf w [] (List.append_nil _).symm
  obtain ⟨u,hu,he⟩ := make_product h.walk i hf
  have ht : I ⊆ S.erase i := fun j hj =>
    Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hj),h.inside hj⟩
  have hs : Comparison P r s (S.erase i) I x b u H := by
    refine ⟨hu,changes_legal he.symm ?_,?_,ht,fun _ hm => (h.hits _ hm).transfer he.symm⟩
    · exact fun _ _ e _ hj => h.legal _ _ e _ (Finset.mem_erase.mp hj).2
    · intro j hj
      rw [changes_effect he]
      exact h.small _ (Finset.mem_erase.mp hj).2
  refine ⟨u,hs,?_⟩
  intro g T K A h'
  obtain ⟨hg,h₀⟩ := h'.direction.origin.project
  refine ⟨h₀,⟨hg,h'.direction.norm,?_,h'.direction.gain⟩,?_⟩
  · intro j hj
    by_cases e : j = i
    · subst j;exact h₀.ge
    · exact h'.direction.sign j (Finset.mem_erase.mpr ⟨e,hj⟩)
  intro R hr
  obtain ⟨v,hv,hm,hm'⟩ := h'.travel R hr
  have hp := Store.project_walk (List.Subset.refl _) hv
  obtain ⟨hf',he'⟩ := fit_product hv
  rw [Store.control_pack p hc,Store.control_pack q hq] at hp
  rw [Store.value_pack p hc] at hf' he'
  rw [Store.value_pack q hq] at he'
  have hx : clip x (A+B) i = x i := by
    have := hb [] w rfl i (Finset.mem_singleton_self i)
    rw [effect_nil] at this
    exact min_eq_left (by omega)
  have hm'' := hm.mono ht (y := clip x (A+B)) (fun _ _ => clip_mono (Nat.le_add_right ..) ..)
  refine ⟨_,hp,⟨changes_legal (changes_project B v).symm ?_,?_,?_⟩,
    (hm'.transfer (changes_project B v).symm).mono le_rfl (Nat.le_add_right ..)⟩
  · intro a b e j hj
    by_cases hj' : j = i
    · subst j
      have := hf' a b e
      rw [hx]
      unfold c at this
      omega
    · exact hm''.legal a b e j (Finset.mem_erase.mpr ⟨hj',hj⟩)
  · intro j hj
    rw [Store.projection]
    by_cases hj' : j = i
    · subst j
      rw [hx,show effect v i = effect w i by omega]
      exact h.small _ hi
    · exact hm''.small j (Finset.mem_erase.mpr ⟨hj',hj⟩)
  · rw [Store.projection];exact hm''.large

end VASS.Ordinary.Travel
