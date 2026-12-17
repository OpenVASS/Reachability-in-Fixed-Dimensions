import Proofs.Upper.LineBound.Path

namespace VASS.Ordinary.Raw.Line

open Rounding Journey Linear Linear.Ordered Linear.Grouping
variable {d p q r s b t L T B Q : ℕ} {G H W R w u v a c f g : List (Arc d)}
    {x y z : Config d} {i : Fin d} {e : Arc d}

theorem same_vector (h : cycleRank G ≤ 1) (hi : ¬Silent G i)
    (hh : Related G u v) (he : effect u i = effect v i) : effect u = effect v := by
  have ha : Active (cycleSpace G) (Visits.unitRow i) := by
    unfold Silent at hi
    push Not at hi
    obtain ⟨c,hc,hne⟩ := hi
    refine ⟨liftRow (effect c),Submodule.subset_span ⟨c,hc,rfl⟩,?_⟩
    rw [Visits.eval_unit,liftRow]
    exact_mod_cast hne
  have hm : liftRow (effect u) - liftRow (effect v) ∈
      wall (cycleSpace G) (Visits.unitRow i) := by
    refine mem_wall.mpr ⟨hh.mem,?_⟩
    rw [Visits.eval_unit,Pi.sub_apply,liftRow,liftRow,he,sub_self]
  have hz : ⊥ = wall (cycleSpace G) (Visits.unitRow i) := by
    apply equal_space bot_le
    have := dim_lt ha.wall_lt
    unfold cycleRank at h
    omega
  rw [← hz,Submodule.mem_bot,sub_eq_zero] at hm
  funext j
  have h' := congrFun hm j
  unfold liftRow at h'
  exact_mod_cast h'

theorem supported_floor (hw : Run G x w y) (hs : G ⊆ w)
    (hi : Silent G i) : Floor G x i := by
  intro q u hu
  obtain ⟨v,c,z,he,hv,rfl⟩ := visited hw hs ⟨_,hu⟩
  have h : Related G u v := travel hw.walk hv.walk he hs hu (.nil _) (g := w) rfl
  rw [h.same i hi,← hv.effect_eq]
  exact Int.natCast_nonneg _

theorem supported_shape (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hg : cycleRank G ≤ 1) (hw : Walk G p w q) (hs : G ⊆ w) :
    ∃ u c v n, shape G p q (fixed L) u c v ∧ effect (u ++ copies c n ++ v) = effect w := by
  by_cases h : ∃ i, ¬Silent G i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨u,c,v,n,ha,he⟩ := compress hl hv hw i le_rfl
    exact ⟨u,c,v,n,ha,same_vector hg hi (same_route hw hs (follow ha n)) he⟩
  push Not at h
  obtain ⟨u,hu,he⟩ := ReachControl.simple (G := G) (p := p) (q := q) ⟨w,hw⟩
  refine ⟨u,[],[],0,⟨?_,q,hu,.nil _,.nil _⟩,?_⟩
  · simpa using he.trans (hl.trans (show L ≤ fixed L from Nat.le_add_left ..))
  · simp only [copies_zero,List.append_nil]
    exact funext fun i => (same_route hw hs hu).same i (h i)

end VASS.Ordinary.Raw.Line
