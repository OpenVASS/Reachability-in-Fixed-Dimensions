import Statements.LineBound
import Proofs.Upper.Line.Theorem

namespace VASS.Ordinary.Raw.Line

open Rounding Journey Linear Linear.Ordered Linear.Grouping
variable {d p q r s b t L T B Q : ℕ} {G H W R w u v a c f g : List (Arc d)}
    {x y z : Config d} {i : Fin d} {e : Arc d}

/-- Two paths that differ only by cycles. The extra clause records
the inactive-coordinate consequence without taking a real span. -/
structure Related (G u v : List (Arc d)) : Prop where
  mem : liftRow (effect u) - liftRow (effect v) ∈ cycleSpace G
  same : ∀ i, Silent G i → effect u i = effect v i

theorem Related.symm (h : Related G u v) : Related G v u :=
  ⟨by rw [← neg_sub];exact (cycleSpace G).neg_mem h.mem,fun _ hi => (h.same _ hi).symm⟩

theorem Related.trans (h : Related G u v) (h' : Related G v w) : Related G u w :=
  ⟨by simpa using (cycleSpace G).add_mem h.mem h'.mem,
    fun i hi => (h.same i hi).trans (h'.same i hi)⟩

theorem Related.add (h : Related G u v) (w : List (Arc d)) : Related G (u++w) (v++w) := by
  refine ⟨?_,fun i hi => by rw [effect_append,effect_append,h.same i hi]⟩
  have he : liftRow (effect (u++w)) - liftRow (effect (v++w)) =
      liftRow (effect u) - liftRow (effect v) := by
    funext i
    simp [liftRow,effect_append]
  rw [he]
  exact h.mem

theorem finish_unique (h : Walk G p w q) (h' : Walk G p w r) : q = r := by
  induction h with
  | nil => cases h';rfl
  | cons _ _ ih => exact ih (Walk.cons_iff.mp h').2.2

theorem extend_closed (h : Walk G p u q) (h' : Walk G p (u++v) q) : Related G (u++v) u := by
  obtain ⟨s,hs,hv⟩ := h'.cut
  obtain rfl := finish_unique hs h
  have he : liftRow (effect (u++v)) - liftRow (effect u) = liftRow (effect v) := by
    funext i;simp [liftRow,effect_append]
  refine ⟨by rw [he];exact closed_space hv,fun i hi => ?_⟩
  rw [effect_append,hv.inactive hi,add_zero]

theorem two_cuts (hu : Walk G p u q) (hv : Walk G p v q) (he : u++a = v++c) :
    Related G u v := by
  rcases List.append_eq_append_iff.mp he with ⟨w,rfl,_⟩|⟨w,rfl,_⟩
  · exact (extend_closed hu hv).symm
  · exact extend_closed hv hu

theorem travel (hw : Walk G r W s) (hc : Walk G r c q) (hW : W = c++f)
    (hs : G ⊆ W) (hv : Walk G p v q) (ha : Walk G r a p) (he : W = a++g) :
    Related G (a++v) c := by
  induction hv generalizing a g with
  | nil => rw [List.append_nil];exact two_cuts ha hc (he.symm.trans hW)
  | @cons e v q h hv ih =>
    obtain ⟨u,w,h',hu,_⟩ := hw.at_source (hs h)
    have h₀ := (two_cuts ha hu (he.symm.trans h')).add (e::v)
    have h₁ := ih hc (hu.append (.single h)) (g := w) (by simp [h'])
    rw [List.append_assoc,List.singleton_append] at h₁
    exact h₀.trans h₁

theorem same_route (hw : Walk G p w q) (hs : G ⊆ w) (hv : Walk G p v q) :
    Related G v w :=
  travel hw hw (f := []) (by simp) hs hv (.nil _) (g := w) rfl

end VASS.Ordinary.Raw.Line
