import Statements.WalkPrices
import Proofs.Upper.Ordered.Price
import Proofs.Upper.Visits.Values
import Proofs.Upper.Graph.Components

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered

variable {d c D L V E : ℕ} {G w : List (Arc d)} {H : Submodule ℝ (Stock d)}
    {A : Fin c → Row d} {p : ℕ}

theorem simple_mem (hc : CoversCycles G A D) (hd : 0 < D)
    (hm : ∀ a, liftRow (A a) ∈ H) (hs : SimpleCycle G w) : liftRow (effect w) ∈ H := by
  obtain ⟨a,ha⟩ := hc w hs
  have he : liftRow (A a) = (D : ℝ) • liftRow (effect w) := by
    funext i;simp [liftRow,ha]
  have ht := H.smul_mem (D : ℝ)⁻¹ (hm a)
  have hn : (D : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rwa [he,inv_smul_smul₀ hn] at ht

theorem flatten_mem (hc : CoversCycles G A D) (hd : 0 < D)
    (hm : ∀ a, liftRow (A a) ∈ H) (cs : List (List (Arc d)))
    (hs : ∀ u ∈ cs, SimpleCycle G u) : liftRow (effect cs.flatten) ∈ H := by
  induction cs with
  | nil =>
    have he : liftRow (effect ([] : List (Arc d))) = 0 := by funext i;simp [liftRow]
    rw [List.flatten_nil,he];exact H.zero_mem
  | cons u cs ih =>
    have he : liftRow (effect (u ++ cs.flatten)) =
        liftRow (effect u) + liftRow (effect cs.flatten) := by
      funext i;simp [liftRow,effect_append]
    rw [List.flatten_cons,he]
    exact H.add_mem (simple_mem hc hd hm (hs u List.mem_cons_self))
      (ih fun _ hu => hs _ (List.mem_cons_of_mem _ hu))

theorem closed_mem (hc : CoversCycles G A D) (hd : 0 < D)
    (hm : ∀ a, liftRow (A a) ∈ H) (hw : Walk G p w p) : liftRow (effect w) ∈ H := by
  obtain ⟨cs,hs,hp⟩ := hw.cycles
  rw [effect_perm hp]
  exact flatten_mem hc hd hm cs hs

def silent (H : Submodule ℝ (Stock d)) (f : Row d) : Submodule ℝ (Stock d) where
  carrier := {x | x ∈ H ∧ evaluate f x = 0}
  add_mem' := fun {x y} h g =>
    ⟨H.add_mem h.1 g.1, by rw [evaluate_add,h.2,g.2,add_zero]⟩
  zero_mem' := ⟨H.zero_mem,evaluate_zero _⟩
  smul_mem' := fun t x h =>
    ⟨H.smul_mem _ h.1, by rw [Visits.eval_scale,h.2,mul_zero]⟩

theorem silent_lt {f : Row d} (h : ∃ v ∈ H, evaluate f v ≠ 0) : silent H f < H := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨fun _ hu => hu.1,fun h' => he (h' hv).2⟩

theorem product_mem (hc : CoversCycles G A D) (hd : 0 < D)
    (hm : ∀ a, liftRow (A a) ∈ H) {f : Row d} {B : ℕ}
    {G' : List (Arc d)} (hs : G' ⊆ Store.product G f B) (hw : Walk G' p w p) :
    liftRow (effect w) ∈ silent H f := by
  have h₁ := closed_mem hc hd hm (Store.project_walk hs hw)
  rw [Store.projection] at h₁
  refine ⟨h₁,?_⟩
  rw [evaluate_lift]
  exact_mod_cast (show charge f (effect w) = 0 from Store.cycle_zero hs hw)

end VASS.Ordinary.Journey
