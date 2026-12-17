import Proofs.Upper.FreeSelection.Cost

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : ℕ} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

variable {C D' : Visit d L} {cs ds us vs : List (Visit d L)}
    {js : List (Journey d)} {bs : List (Arc d)}
variable {R μ : ℕ → ℕ} {Ω Ω' : Finset (Letter d L)}

theorem Coarsens.preserves (h : Coarsens m₀ m₁) : Ledger.Preserves m₀ m₁ := ⟨h.total,h.cost⟩

theorem Visits.bounds (h : Visits G A a b (C::cs)) :
    C.first = a ∧ C.Valid G A ∧ Visits G A (C.last+1) b cs := by
  cases h with
  | cons hv ht => exact ⟨rfl,hv,ht⟩

theorem Visits.nonnil (h : Visits G A a b cs) (hn : cs ≠ []) : a < b := by
  cases h with
  | nil => contradiction
  | cons hv ht => exact Nat.lt_of_le_of_lt hv.order ht.le

namespace Free

/-- Flexibility at the lower endpoint lets a section with no visits
start at its preceding cut. -/
def Choice (G : List (Arc d)) (A : Chunk d) (M T a b : ℕ) (cs : List (Visit d L)) :=
  ∀ j, j ≤ a → j ≤ b-1 → ∃ t, AtPeaks G A M T j (b-1) t ∧ t.length ≤ cs.length*M ∧
    Ledger.Preserves (cs.flatMap Visit.moves) (t.map Site.move)

theorem Choice.nil : Choice G A M T a a ([] : List (Visit d L)) :=
  fun _ _ h => ⟨[],.nil h,by simp,.refl _⟩

theorem Choice.append (h : Choice G A M T a b cs) (g : Choice G A M T b c ds)
    (ha : a < b) (hb : b ≤ c) : Choice G A M T a c (cs++ds) := by
  intro i hi _
  obtain ⟨t,ht,hn,hp⟩ := h i hi (by omega)
  obtain ⟨l,hl,hn',hp'⟩ := g (b-1) (by omega) (by omega)
  refine ⟨_,ht.append hl,?_,?_⟩
  · rw [List.length_append,List.length_append,Nat.add_mul]
    exact Nat.add_le_add hn hn'
  · rw [List.flatMap_append,List.map_append]
    exact hp.append hp'

theorem failed (hc : VisitTest G A L μ) (h : Visits G A a (k+1) cs)
    (hk : k ≤ A.word.length) (hn : cs ≠ []) (hf : ¬AllRaised G A B k)
    (hB : B ≤ X) (T : ℕ) : Choice G A (μ X) T a (k+1) cs := by
  have ha := h.nonnil hn
  have hs := h.source ha
  rw [Nat.add_sub_cancel] at hs
  obtain ⟨t,ht,hl,hp⟩ := hc.failed B k hk hf a k T (by omega) le_rfl _ hs
  intro j hj _
  exact ⟨t,(ht.sub hj le_rfl).relax (hc.increasing hB) le_rfl,
    (hl.trans (hc.increasing hB)).trans
      (Nat.le_mul_of_pos_left _ (List.length_pos_of_ne_nil hn)),hp.preserves⟩

end Free
end VASS.Ordinary.Raw.Terminal
