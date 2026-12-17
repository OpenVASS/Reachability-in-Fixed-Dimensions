import Statements.MultiStore
import Proofs.Upper.Graph.Components

namespace VASS.Ordinary.MultiStore

variable {d B : ℕ} {G H w : List (Arc d)} {f : Row d} {fs : List (Row d)}
    {p q : ℕ} {a : Arc d} {x y : Config d}

theorem length_bound (G : List (Arc d)) (B : ℕ) (fs : List (Row d)) :
    (graph G B fs).length ≤ G.length * Store.width B ^ fs.length := by
  induction fs with
  | nil => simp [graph]
  | cons f fs ih =>
    rw [graph,List.length_cons,pow_succ,← Nat.mul_assoc]
    exact (Store.length_bound _ f B).trans (Nat.mul_le_mul_right _ ih)

theorem edge (h : a ∈ graph G B fs) : project B fs a ∈ G := by
  induction fs generalizing a with
  | nil => exact h
  | cons f fs ih => exact ih (Store.edge_facts (G := graph G B fs) h).1

theorem down_run (hs : H ⊆ graph G B fs) (h : Run H x w y) :
    Run G (forget B fs x) (w.map (project B fs)) (forget B fs y) := by
  induction h with
  | nil => exact .nil _
  | @cons x y z a w ha hf _ ih =>
    exact .cons (y := forget B fs y) (edge (hs ha)) ⟨congrArg (control B fs) hf.1,
      congrArg (control B fs) hf.2.1,hf.2.2⟩ ih

theorem down_walk (hs : H ⊆ graph G B fs) (h : Walk H p w q) :
    Walk G (control B fs p) (w.map (project B fs)) (control B fs q) :=
  h.map _ _ (fun _ ha => edge (hs ha)) (fun _ => rfl) (fun _ => rfl)

theorem effect_project (B : ℕ) (fs : List (Row d)) (w : List (Arc d)) :
    effect (w.map (project B fs)) = effect w := by
  funext j
  simp only [effect,List.map_map]
  rfl

theorem closed (hs : H ⊆ graph G B fs) (h : Walk H p w p) :
    ∀ f ∈ fs, cost f w = 0 := by
  induction fs generalizing H w p with
  | nil => simp
  | cons f fs ih =>
    rw [graph] at hs
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Store.cycle_zero hs h
    · have he := ih (List.Subset.refl _) (Store.project_walk hs h) g hg
      rwa [cost,Store.projection] at he

theorem projects : Projects := by
  intro d G B fs
  refine ⟨length_bound G B fs,fun H hs => ⟨fun _ he => edge (hs he),
    fun _ _ _ h => down_run hs h,fun _ _ h =>
    ⟨down_walk hs h,effect_project _ _ _,closed hs h⟩⟩⟩

end VASS.Ordinary.MultiStore
