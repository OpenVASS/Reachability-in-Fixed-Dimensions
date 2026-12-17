import Proofs.Upper.SharedPeaks.Prefix

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

namespace Share

theorem covered (hd : 0 < D) (hx : 0 ≤ α i)
    (hh : 0 < effect v i ∨ Reaches α v i T) :
    Reaches α (copies v (D*(T+1))) i T := by
  rcases hh with h|h
  · refine ⟨_,[],(List.append_nil _).symm,?_⟩
    rw [effect_copies]
    have h₁ : (T : ℤ) ≤ (↑(D*(T+1)) : ℤ) := Int.ofNat_le.mpr
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hd))
    exact (h₁.trans (le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega))).trans
      (le_add_of_nonneg_left hx)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hd (Nat.succ_pos T)).ne'
  rw [hn,copies_succ]
  exact h.early _

theorem Follows.circuit (h : Follows W α D T u w) (hd : 0 < D)
    (hs : pending W α w T ⊆ F) (hl : Legal F (α+effect u) v)
    (hn : ∀ i ∈ F, 0 ≤ effect v i) :
    Follows W α D T u (w++copies v (D*(T+1))) := by
  rw [← List.append_nil u]
  apply h.extend
  · intro i
    simp only [effect_nil,sub_zero,effect_copies,Nat.cast_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact fun _ _ e _ hi => hl.copies hn _ _ _ e _ (hs hi)
  intro i hi hm
  have hz : effect v i = 0 := le_antisymm
    (le_of_not_gt fun hp => hm (covered hd (hl.start i (hs hi)) (.inl hp))) (hn i (hs hi))
  refine ⟨by simp [hz],fun h' => ?_⟩
  simpa using hm (h'.early (copies v (D*(T+1))))

def Closed (G : List (Arc d)) (W : Finset (Fin d)) (q : ℕ) (α : Row d)
    (T : ℕ) (u w : List (Arc d)) :=
  ∀ (v : List (Arc d)) F, Walk G q v q → pending W α w T ⊆ F →
    Legal F (α + effect u) v → (∀ j ∈ F, 0 ≤ effect v j) →
    ∀ i ∈ pending W α w T, ¬(0 < effect v i ∨ Reaches (α + effect u) v i T)

theorem close (h : Follows W α D T u w) (hd : 0 < D) (G : List (Arc d)) (q : ℕ) :
    ∃ v, Walk G q v q ∧ Follows W α D T u (w++v) ∧ Closed G W q α T u (w++v) := by
  classical
  have ex : ∃ n, ∃ v, Walk G q v q ∧ Follows W α D T u (w++v) ∧
      (pending W α (w++v) T).card = n :=
    ⟨_,[],.nil _,by simpa,rfl⟩
  obtain ⟨v,hv,h₁,he⟩ := Nat.find_spec ex
  refine ⟨v,hv,h₁,?_⟩
  intro g F hg hs hl hn i hi hh
  let a := copies g (D*(T+1))
  have hf : Follows W α D T u (w++v++a) := h₁.circuit hd hs hl hn
  have hc : (pending W α (w++v) T).card ≤ (pending W α (w++v++a) T).card := by
    rw [he,List.append_assoc]
    exact Nat.find_min' ex ⟨v++a,hv.append (hg.copies _),by rwa [← List.append_assoc],rfl⟩
  have hi' := (Finset.eq_of_subset_of_card_le (shrinks a) hc).symm ▸ hi
  exact h₁.after hi' (covered hd (hl.start i (hs hi)) hh)

end Share
end VASS.Ordinary.Raw.Terminal
