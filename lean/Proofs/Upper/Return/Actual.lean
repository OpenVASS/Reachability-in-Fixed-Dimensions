import Statements.Return
import Proofs.Upper.Euler.Legal

namespace VASS.Ordinary.Travel

variable {d p q V L A M B : ℕ} {G H w u v : List (Arc d)} {S F U : Finset (Fin d)}
    {x : Row d} {D : Lift d} {z y : Config d}

def stocks (z : Config d) : Row d := fun i => z.stock i

theorem execute (h : Walk G p w q) (hz : z.pc = p) (hl : Legal Finset.univ (stocks z) w) :
    ∃ y, Run G z w y ∧ y.pc = q := by
  induction h generalizing z with
  | nil => exact ⟨_,.nil _,hz⟩
  | @cons a w q ha hw ih =>
    have hp (i) : 0 ≤ stocks z i + a.change i := by
      simpa using hl [a] w rfl i (Finset.mem_univ i)
    let b : Config d := ⟨a.dst,fun i => (stocks z i + a.change i).toNat⟩
    have he (i) : stocks b i = stocks z i + a.change i := Int.toNat_of_nonneg (hp _)
    have hf : a.Fires z b := ⟨hz,rfl,he⟩
    have ht : Legal Finset.univ (stocks b) w := by
      rintro u v rfl i hi
      rw [he,add_assoc,← effect_cons]
      exact hl (a::u) v rfl i hi
    obtain ⟨y,hy,he'⟩ := ih (z := b) rfl ht
    exact ⟨y,.cons ha hf hy,he'⟩

theorem paid (hw : Walk G p w q) (hv : BoundUpdates G V) (hl : Legal S x w) (N : ℕ) :
    ∃ z y, z.pc = p ∧ y.pc = q ∧ Run G z w y ∧
      (∀ i ∈ S, stocks z i = x i) ∧ ∀ i ∉ S, N ≤ z.stock i := by
  let z : Config d := ⟨p,fun i => if i ∈ S then (x i).toNat else N+V*w.length⟩
  have hs (i) (hi : i ∈ S) : stocks z i = x i := by
    simp only [stocks,z,if_pos hi,Int.toNat_of_nonneg (hl.start i hi)]
  have hi (i) (h : i ∉ S) : z.stock i = N+V*w.length := if_neg h
  have hg : Legal (Finset.univ \ S) (stocks z) w := by
    apply Legal.by_length hw.subset hv
    intro i h
    rw [stocks,hi _ (Finset.mem_sdiff.mp h).2]
    exact_mod_cast Nat.le_add_left _ _
  have he : Legal Finset.univ (stocks z) w := by
    intro u v e i h
    by_cases hm : i ∈ S
    · rw [hs _ hm];exact hl u v e i hm
    · exact hg u v e i (Finset.mem_sdiff.mpr ⟨h,hm⟩)
  obtain ⟨y,hy,ht⟩ := execute hw (z := z) rfl he
  exact ⟨z,y,rfl,ht,hy,hs,fun i h => by rw [hi _ h];exact Nat.le_add_right _ _⟩

theorem actual (hw : Run G z w y) (hs : ∀ i ∈ S, stocks z i = x i) : Legal S x w := by
  rintro u v rfl i hi
  obtain ⟨a,ha,_⟩ := hw.cut
  rw [← hs _ hi,stocks,← ha.effect_eq]
  exact Int.natCast_nonneg _

end VASS.Ordinary.Travel
