import Statements.Paths
import Proofs.Upper.Walk

/-! Control paths and their cuts. -/

namespace VASS.Ordinary

variable {d : ℕ} {G H u v w : List (Arc d)} {p q r : ℕ} {a : Arc d}

theorem Walk.single (ha : a ∈ G) : Walk G a.src [a] a.dst := .cons ha (.nil _)

theorem Walk.cons_iff : Walk G p (a::w) q ↔ p = a.src ∧ a ∈ G ∧ Walk G a.dst w q := by
  constructor
  · intro h;cases h with
    | cons ha h => exact ⟨rfl,ha,h⟩
  · rintro ⟨rfl,ha,h⟩;exact .cons ha h

theorem Walk.append (h : Walk G p u q) (g : Walk G q v r) : Walk G p (u ++ v) r := by
  induction h with
  | nil => exact g
  | cons ha _ ih => exact .cons ha (ih g)

theorem Walk.cut (h : Walk G p (u ++ v) q) : ∃ r, Walk G p u r ∧ Walk G r v q := by
  induction u generalizing p with
  | nil => exact ⟨_,.nil _,h⟩
  | cons a u ih =>
    cases h with
    | cons ha h =>
      obtain ⟨r,h₁,h₂⟩ := ih h
      exact ⟨r,.cons ha h₁,h₂⟩

theorem Walk.subset (h : Walk G p w q) : w ⊆ G := by
  induction h with
  | nil => simp
  | cons ha _ ih => exact List.cons_subset.mpr ⟨ha,ih⟩

theorem Walk.mono (h : Walk G p w q) (g : G ⊆ H) : Walk H p w q := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih => exact .cons (g ha) ih

theorem Walk.map (h : Walk G p w q) (f : ℕ → ℕ) (g : Arc d → Arc d)
    (he : ∀ a ∈ G, g a ∈ H) (hs : ∀ a, (g a).src = f a.src) (ht : ∀ a, (g a).dst = f a.dst) :
    Walk H (f p) (w.map g) (f q) := by
  induction h with
  | nil => exact .nil _
  | @cons a w q ha _ ih =>
    rw [List.map_cons,Walk.cons_iff,hs,ht]
    exact ⟨rfl,he a ha,ih⟩

theorem Run.walk {x y : Config d} (h : Run G x w y) : Walk G x.pc w y.pc := by
  induction h with
  | nil => exact .nil _
  | cons ha hf _ ih =>
    rw [hf.2.1] at ih
    exact Walk.cons_iff.mpr ⟨hf.1,ha,ih⟩

theorem Walk.at_source (h : Walk G p w q) (he : a ∈ w) :
    ∃ u v, w = u ++ a::v ∧ Walk G p u a.src ∧ Walk G a.dst v q := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem he
  obtain ⟨r,hu,hv⟩ := h.cut
  obtain ⟨rfl,_,hv⟩ := Walk.cons_iff.mp hv
  exact ⟨u,v,rfl,hu,hv⟩

theorem Walk.endpoint (h : Walk G p w q) (he : r ∈ w.map Arc.src ++ [q]) :
    ∃ u v, w = u ++ v ∧ Walk G p u r ∧ Walk G r v q := by
  rcases List.mem_append.mp he with hs|ht
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    obtain ⟨u,v,h₀,h₁,h₂⟩ := h.at_source ha
    exact ⟨u,a::v,h₀,h₁,.cons (h.subset ha) h₂⟩
  · obtain rfl := List.mem_singleton.mp ht
    exact ⟨w,[],(List.append_nil _).symm,h,.nil _⟩

theorem ReachControl.trans (h : ReachControl G p q) (g : ReachControl G q r) :
    ReachControl G p r := by
  obtain ⟨_,hu⟩ := h
  obtain ⟨_,hv⟩ := g
  exact ⟨_,hu.append hv⟩

theorem Walk.component (h : Walk G p w p) (he : q ∈ w.map Arc.src ++ [p])
    (hg : r ∈ w.map Arc.src ++ [p]) : SameComponent G q r := by
  obtain ⟨_,_,_,hq,hq'⟩ := h.endpoint he
  obtain ⟨_,_,_,hr,hr'⟩ := h.endpoint hg
  exact ⟨⟨_,hq'.append hr⟩,⟨_,hr'.append hq⟩⟩

end VASS.Ordinary
