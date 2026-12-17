import Statements.Store

/-! Storing a list of linear readings at the same time. -/

namespace VASS.Ordinary.MultiStore

variable {d : ℕ}

def graph (G : List (Arc d)) (B : ℕ) : List (Row d) → List (Arc d)
  | [] => G
  | f::fs => Store.product (graph G B fs) f B

def lift (B : ℕ) (x : Config d) : List (Row d) → Config d
  | [] => x
  | f::fs => Store.liftConfig f B (lift B x fs)

def control (B : ℕ) : List (Row d) → ℕ → ℕ
  | [] => id
  | _::fs => control B fs ∘ Store.control B

def project (B : ℕ) (fs : List (Row d)) (e : Arc d) : Arc d :=
  ⟨control B fs e.src,control B fs e.dst,e.change⟩

def forget (B : ℕ) (fs : List (Row d)) (x : Config d) : Config d :=
  ⟨control B fs x.pc,x.stock⟩

def Correct : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (B : ℕ) (fs : List (Row d))
    (x y : Config d) (w : List (Arc d)),
    Run G x w y ∧ (∀ f ∈ fs, Store.InBox G f B x w) ↔
    (∀ f ∈ fs, (Linear.read f x.stock).natAbs ≤ B) ∧
    ∃ u, Run (graph G B fs) (lift B x fs) u (lift B y fs) ∧ u.map (project B fs) = w

/-- The projection works on arbitrary subgraphs, even without a
consistency assumption on the starting readout. -/
def Projects : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (B : ℕ) (fs : List (Row d)),
    (graph G B fs).length ≤ G.length * Store.width B ^ fs.length ∧
    ∀ H, H ⊆ graph G B fs →
      (∀ a ∈ H, project B fs a ∈ G) ∧
      (∀ x w y, Run H x w y →
        Run G (forget B fs x) (w.map (project B fs)) (forget B fs y)) ∧
      ∀ p w, Walk H p w p →
        Walk G (control B fs p) (w.map (project B fs)) (control B fs p) ∧
        effect (w.map (project B fs)) = effect w ∧ ∀ f ∈ fs, cost f w = 0

end VASS.Ordinary.MultiStore
