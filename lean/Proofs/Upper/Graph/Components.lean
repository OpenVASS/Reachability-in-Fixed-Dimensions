import Proofs.Upper.Graph.Address
import Proofs.Upper.Graph.Prices

/-! With one weak cycle sign, the product projection is injective
within every SCC, even after restricting the graph. -/

namespace VASS.Ordinary.Store

variable {d B p q : ℕ} {G H w : List (Arc d)} {f : Row d}

theorem project_walk (hs : H ⊆ product G f B) (h : Walk H p w q) :
    Walk G (control B p) (w.map (project B)) (control B q) :=
  h.map _ _ (fun _ he => (edge_facts (hs he)).1) (fun _ => rfl) (fun _ => rfl)

theorem projection (B : ℕ) (w : List (Arc d)) : effect (w.map (project B)) = effect w := by
  funext i
  simp only [effect,List.map_map]
  rfl

theorem store_cost (hs : H ⊆ product G f B) (h : Walk H p w q) :
    value B q = value B p + cost f w := by
  induction h with
  | nil => simp
  | cons ha _ ih => rw [ih,(edge_facts (hs ha)).2,cost_cons,add_assoc]

theorem cycle_zero (hs : H ⊆ product G f B) (h : Walk H p w p) : cost f w = 0 := by
  have := store_cost hs h
  omega

theorem one_way (hn : CycleNonnegative G f) (hs : H ⊆ product G f B)
    (h : ReachControl H p q) (e : control B p = control B q) : value B p ≤ value B q := by
  obtain ⟨w,hw⟩ := h
  have hp := project_walk hs hw
  rw [e] at hp
  have he := hn.closed hp
  rw [cost,projection] at he
  exact (le_add_of_nonneg_right he).trans (store_cost hs hw).ge

theorem injective_components : InjectiveComponents := by
  intro d G f hn B H hs p q h e
  exact ext e (le_antisymm (one_way hn hs h.1 e) (one_way hn hs h.2 e.symm))

theorem simple_projection (hn : CycleNonnegative G f) (hs : H ⊆ product G f B)
    (h : SimpleCycle H w) : SimpleCycle G (w.map (project B)) := by
  obtain ⟨⟨p,hp⟩,hw,he⟩ := h
  refine ⟨⟨_,project_walk hs hp⟩,by simpa using hw,?_⟩
  have h₁ : (w.map (project B)).map Arc.src = (w.map Arc.src).map (control B) := by
    rw [List.map_map,List.map_map]
    rfl
  rw [h₁]
  apply he.map_on
  intro i hi j hj e
  exact injective_components G f hn B H hs i j
    (hp.component (List.mem_append_left _ hi) (List.mem_append_left _ hj)) e

end VASS.Ordinary.Store
