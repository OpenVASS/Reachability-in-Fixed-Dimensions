import Proofs.Upper.Graph.Erase
import Proofs.Upper.Graph.Effects
import Statements.Store

/-! A price with one weak sign on simple cycles has that sign on
all closed walks. An open walk can lose at most a simple-path price. -/

namespace VASS.Ordinary

variable {d : ℕ} {f : Row d} {G w : List (Arc d)} {p q : ℕ} {M : ℕ}

theorem CycleNonnegative.list (h : CycleNonnegative G f) (cs : List (List (Arc d)))
    (he : ∀ c ∈ cs, SimpleCycle G c) : 0 ≤ cost f cs.flatten := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatten_cons,cost_append]
    exact add_nonneg (h _ (he _ List.mem_cons_self))
      (ih fun _ h' => he _ (List.mem_cons_of_mem _ h'))

theorem CycleNonnegative.closed (h : CycleNonnegative G f) (e : Walk G p w p) :
    0 ≤ cost f w := by
  obtain ⟨cs,hc,hp⟩ := e.cycles
  rw [cost_perm f hp]
  exact h.list cs hc

theorem cost_bound (e : w ⊆ G) (h : ∀ a ∈ G, (pairing f a.change).natAbs ≤ M) :
    (cost f w).natAbs ≤ w.length * M := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.cons_subset.mp e
    rw [cost_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ M]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h _ ha) (ih hw))

theorem CycleNonnegative.loss (h : CycleNonnegative G f) (e : Walk G p w q)
    (hm : ∀ a ∈ G, (pairing f a.change).natAbs ≤ M) :
    -((G.length * M : ℕ) : ℤ) ≤ cost f w := by
  obtain ⟨r,cs,hr,hs,hc,hp⟩ := cycle_erasure _ _ _ _ e
  have h₀ := (cost_bound hr.subset hm).trans (Nat.mul_le_mul_right _
    (hr.length_le hs.of_append_left))
  have h₁ := h.list cs hc
  rw [cost_perm f hp,cost_append]
  omega

theorem CycleNonnegative.box {x y : Config d} (h : CycleNonnegative G f)
    (e : Run G x w y) (hm : ∀ a ∈ G, (pairing f a.change).natAbs ≤ M) :
    Store.InBox G f (max (Linear.read f x.stock).natAbs (Linear.read f y.stock).natAbs +
      G.length*M) x w := by
  rintro u v z rfl hu
  have hv := e.cut_unique hu
  have h₀ := h.loss hu.walk hm
  have h₁ := h.loss hv.walk hm
  have h₂ := hu.cost_eq f
  have h₃ := hv.cost_eq f
  omega

end VASS.Ordinary
