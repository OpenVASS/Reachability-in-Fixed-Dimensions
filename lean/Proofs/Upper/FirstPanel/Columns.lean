import Statements.CentralPaths
import Proofs.Upper.Annihilator.Panel
import Proofs.Upper.VisitRule.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r n b s p q L B D : ℕ} {G w u v : List (Arc d)} {J : Finset (Fin d)}
  {F : Fin l → Journey d} {Z : Fin (l+1) → ℕ} {t : Fin l → List (Arc d)}
  {A : Spine d l r}


namespace MiddleData

def AllCycles (G : List (Arc d)) (C : Fin r → List (Arc d)) :=
  (∀ i, C i = [] ∨ SimpleCycle G (C i)) ∧
  ∀ w, SimpleCycle G w → ∃ i, C i = w

theorem padded (G : List (Arc d)) (h : G.length ≤ L) :
    ∃ C : Fin ((L+1)^L) → List (Arc d), AllCycles G C := by
  obtain ⟨m,f,hf,hm⟩ := list_cycles G h
  refine ⟨fun i => if e : i.val < m then f ⟨i.val,e⟩ else [],?_,?_⟩
  · intro i
    by_cases e : i.val < m
    · simp only [dif_pos e]
      exact .inr (hf.simple _)
    · exact .inl (dif_neg e)
  · intro w hw
    obtain ⟨i,rfl⟩ := hf.covers w hw
    exact ⟨i.castLE hm,dif_pos i.isLt⟩

theorem incl (F : Fin l → Journey d) (k : Fin l) :
    cycleSpace (F k).graph ≤ jointSpace F := le_iSup (fun j => cycleSpace (F j).graph) k

variable {C : Fin l → Fin r → List (Arc d)} {T : Fin l → List (Arc d)}

def stem (Z : Fin (l+1) → ℕ) (F : Fin l → Journey d)
    (T : Fin l → List (Arc d)) (C : Fin l → Fin r → List (Arc d))
    (u : Fin l → List (Arc d)) : Spine d l r :=
  ⟨Z,fun k => (F k).graph,T,u,C⟩

theorem space_eq (hc : ∀ k, AllCycles (F k).graph (C k)) :
    (stem Z F T C t).space = jointSpace F := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨k,j⟩,rfl⟩
    change liftRow (effect (C k j)) ∈ jointSpace F
    rcases (hc k).1 j with he|he
    · rw [he,show liftRow (effect ([] : List (Arc d))) = 0 by ext;simp [liftRow]]
      exact Submodule.zero_mem _
    · exact incl F k (Submodule.subset_span ⟨_,he,rfl⟩)
  · apply iSup_le
    intro k
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨j,rfl⟩ := (hc k).2 w hw
    exact Submodule.subset_span ⟨(k,j),rfl⟩

theorem minor (h : MiddleData G J F Z t L) (hc : ∀ k, AllCycles (F k).graph (C k)) :
    MinorBound (stem Z F T C t).matrix (minorSize d (L*L)) := by
  have hb : Fits (L*L) (stem Z F T C t).matrix := by
    rintro i ⟨k,j⟩
    change (effect (C k j) i).natAbs ≤ L*L
    rcases (hc k).1 j with he|he
    · simp [he]
    obtain ⟨p,hp⟩ := he.1
    exact (effect_bound (hp.subset.trans (h.sub k)) i L (fun _ ha => h.updates _ ha i)).trans
      (Nat.mul_le_mul_right _ (he.length_le.trans (h.small k)))
  simpa only [Fintype.card_fin] using entry_minors _ _ hb

theorem support_zero (h : MiddleData G J F Z t L) (k : Fin l) (i : Fin d) (hi : i ∉ J)
    (hw : Walk (F k).graph p w p) : effect w i = 0 := by
  have he := h.support _ (incl F k (closed_space hw)) i hi
  simpa [liftRow] using he

end MiddleData
end VASS.Ordinary.Raw.Terminal
