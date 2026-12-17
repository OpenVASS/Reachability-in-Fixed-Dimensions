import Statements.Uncovered
import Proofs.Upper.MultiStore.Correct
import Proofs.Upper.Normals.Levels

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping

variable {d M E B Q : ℕ} {W : Journey d} {f : Row d} {H K : Space d}
    {G G' w : List (Arc d)} {p : ℕ}

theorem effects_closed (he : effects G ⊆ H) (h : Walk G p w p) :
    liftRow (effect w) ∈ H := by
  obtain ⟨cs,hc,hp⟩ := h.cycles
  rw [effect_perm hp]
  clear hp
  induction cs with
  | nil =>
    have heq : liftRow (effect ([] : List (Arc d))) = 0 := by funext i;simp [liftRow]
    rw [List.flatten_nil,heq]
    exact H.zero_mem
  | cons u cs ih =>
    have heq : liftRow (effect (u ++ cs.flatten)) =
        liftRow (effect u) + liftRow (effect cs.flatten) := by
      funext i;simp [liftRow,effect_append]
    rw [List.flatten_cons,heq]
    exact H.add_mem (he ⟨u,hc _ List.mem_cons_self,rfl⟩)
      (ih fun v hv => hc _ (List.mem_cons_of_mem _ hv))

theorem zero_effects (hs : CycleNonnegative G f) (hg : G' ⊆ Store.product G f B) :
    effects G' ⊆ zeroSpan (effects G) f := by
  rintro _ ⟨u,hu,rfl⟩
  have hp := Store.simple_projection hs hg hu
  have he : liftRow (effect u) ∈ effects G :=
    ⟨_,hp,congrArg liftRow (Store.projection _ _)⟩
  obtain ⟨p,hw⟩ := hu.1
  have hz : charge f (effect u) = 0 := Store.cycle_zero hg hw
  exact Submodule.subset_span (show _ ∈ {x ∈ effects G | evaluate f x = 0} from
    ⟨he,by rw [evaluate_lift,hz,Int.cast_zero]⟩)

theorem shrunk (hw : Run W.graph W.start W.word W.finish) {fs : List (Row d)}
    (hl : fs.length ≤ d) (hm : ∀ g ∈ fs, PriceBound g (B+1)) (hq : Q ≤ capacity d M E B)
    (hk : K ≤ H) (hd : dimension K + 2 ≤ dimension H)
    (hb : ∀ g ∈ fs, Store.InBox W.graph g Q W.start W.word)
    (hc : ∀ G, G ⊆ MultiStore.graph W.graph Q fs →
      ∀ p u, Walk G p u p → liftRow (effect u) ∈ K) :
    W.Shrunk H M E B := by
  refine ⟨fs,Q,K,hl,hm,hq,hk,hd,?_,hb,
    ((MultiStore.correct _ _ _ _ _ _).mp ⟨hw,hb⟩).2,hc⟩
  have hh : Store.width Q ≤ Store.width (capacity d M E B) := by unfold Store.width;omega
  exact (MultiStore.length_bound _ _ _).trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hh _).trans
      (Nat.pow_le_pow_right (Store.positive _) hl)))

end VASS.Ordinary.Journey
