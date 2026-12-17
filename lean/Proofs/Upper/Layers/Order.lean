import Proofs.Upper.Layers.Edges

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}


def count (p : ℕ) := (stage p+1)/2

@[simp] theorem count_port (k p : ℕ) : count (port k p) = k := by
  rw [count,stage_port];omega

@[simp] theorem count_middle (k p : ℕ) : count (middle k p) = k+1 := by
  rw [count,stage_middle];omega

theorem payment (h : Walk (graph G m c) p w q) :
    count p ≤ count q ∧ w.filter tag =
      (List.range' (count p) (count q - count p)).map fun k => debit k (c k) := by
  induction h with
  | nil => simp
  | @cons a w q ha _ ih =>
    obtain ⟨hl,he⟩ := ih
    rw [List.filter_cons,he]
    rcases mem.mp ha with ⟨k,_,b,_,rfl⟩|⟨k,_,rfl|rfl⟩
    · rw [tag_copy]
      simp only [copy,relabel,count_port] at hl ⊢
      exact ⟨hl,rfl⟩
    · rw [tag_debit]
      simp only [debit,count_port,count_middle,↓reduceIte] at hl ⊢
      refine ⟨by omega,?_⟩
      conv =>
        rhs
        rw [show count q-k = count q-(k+1)+1 by omega,List.range']
      rfl
    · rw [tag_refund]
      simp only [refund,count_port,count_middle] at hl ⊢
      exact ⟨hl,rfl⟩

theorem forced (G : List (Arc d)) (m : ℕ) (c : ℕ → Check d) : Forced (graph G m c) tag :=
  fun _ _ _ _ hu hv => (payment hu).2.trans (payment hv).2.symm

theorem order (ha : a ∈ graph G m c) : stage a.src ≤ stage a.dst := by
  rcases mem.mp ha with ⟨k,_,b,_,rfl⟩|⟨k,_,rfl|rfl⟩ <;>
    simp only [copy,relabel,debit,refund,stage_port,stage_middle] <;> omega

theorem ordered (h : Walk (graph G m c) p w q) : stage p ≤ stage q := by
  induction h with
  | nil => exact le_rfl
  | cons ha _ ih => exact (order ha).trans ih

theorem same (h : SameComponent (graph G m c) p q) : stage p = stage q := by
  obtain ⟨⟨_,hu⟩,⟨_,hv⟩⟩ := h
  exact le_antisymm (ordered hu) (ordered hv)

end VASS.Ordinary.Travel.Layer
