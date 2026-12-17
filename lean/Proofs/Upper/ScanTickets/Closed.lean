import Statements.ScanTickets
import Proofs.Upper.Euler.Balance
import Proofs.Upper.Graph.Effects

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

variable {M c n L : ℕ} {A : Slice d} {k : Segment d} {g : Row d}
  {s : List (Slice d)} {t : List (Segment d)} {b : Row d}

namespace CoversClosed

variable {G' w : List (Arc d)} {π : ℕ → ℕ}

theorem balanced {w : List (Arc d)} (hv : CoversClosed G V) (hw : w ⊆ G) (hb : Balanced w) :
    liftRow (effect w) ∈ V := by
  by_cases h : w = []
  · subst w
    simp [show liftRow (effect ([] : List (Arc d))) = 0 by ext;simp [liftRow]]
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨t,u,ht,he,hu⟩ := Euler.circuit hw hb he
  have hl := he.length_eq
  simp only [List.length_append,List.length_cons] at hl
  have : u.length < w.length := by omega
  have h₁ := hv e.src (e::t) ht
  have hs : u ⊆ G := fun _ ha => hw (he.symm.subset (List.mem_append_right _ ha))
  have h₂ := balanced hv hs hu
  have hr : liftRow (effect w) = liftRow (effect (e::t)) + liftRow (effect u) := by
    rw [effect_perm he]
    funext i
    simp [liftRow,effect_append,add_assoc]
  rw [hr]
  exact V.add_mem h₁ h₂
termination_by w.length

theorem project (hp : ∀ e ∈ G', projectArc π e ∈ G) (hw : Walk G' p w q) :
    Walk G (π p) (w.map (projectArc π)) (π q) := by
  induction hw with
  | nil => exact .nil _
  | cons he _ ih => exact .cons (hp _ he) ih

theorem pull (hv : CoversClosed G V) (hp : ∀ e ∈ G', projectArc π e ∈ G) :
    CoversClosed G' V := by
  intro p w hw
  have he : effect (w.map (projectArc π)) = effect w := by
    ext i
    simp [effect,Function.comp_def,projectArc]
  rw [← he]
  exact hv _ _ (project hp hw)

theorem generated (hv : CoversClosed G V) (hg : Generated G g) : liftRow g ∈ V := by
  induction hg with
  | zero =>
    rw [show liftRow (0 : Row d) = 0 by ext;simp [liftRow]]
    exact V.zero_mem
  | cycle h => exact hv _ _ h
  | @add a b _ _ ha hb =>
    rw [show liftRow (a+b) = liftRow a + liftRow b by ext;simp [liftRow]]
    exact V.add_mem ha hb
  | @scale a m _ ha =>
    rw [show liftRow (m • a) = (m : ℝ) • liftRow a by ext;simp [liftRow]]
    exact V.smul_mem _ ha

end CoversClosed
end
end VASS.Ordinary.Raw.Terminal
