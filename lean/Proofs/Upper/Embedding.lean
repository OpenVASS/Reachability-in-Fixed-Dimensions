import Statements.Embedding
import Proofs.Upper.Walk
import Proofs.Complexity.Printer
import Proofs.Transducer.Reduction

/-! The two formalizations concern the same reachability problem
on the restricted instances used in the lower bound. -/

namespace VASS

open Ordinary Relation

variable {d : ℕ}

theorem UnitOp.change_iff (a : UnitOp (Fin d)) (x y : Vec (Fin d)) :
    a.Fires x y ↔ ∀ j, (y j : ℤ) = x j + a.change j := by
  cases a with
  | inc i =>
    constructor
    · rintro ⟨hi,h⟩ j
      by_cases e : j = i
      · subst j;simp [change,hi]
      · simp [change,e,h j e]
    · intro h
      refine ⟨?_,fun j he => ?_⟩
      · have := h i
        simp [change] at this
        omega
      · simpa [change,he] using h j
  | dec i =>
    constructor
    · rintro ⟨hi,h⟩ j
      by_cases e : j = i
      · subst j;simp [change,hi]
      · simp [change,e,h j e]
    · intro h
      refine ⟨?_,fun j he => ?_⟩
      · have := h i
        simp [change] at this
        omega
      · simpa [change,he] using h j

def embedConfig (x : State × Vec (Fin d)) : Config d := ⟨x.1.number,x.2⟩

variable {G : Graph (Fin d)} {x y : State × Vec (Fin d)}

theorem path_embed (h : ReflTransGen (Step G) x y) :
    ∃ w, Run (G.map Edge.arc) (embedConfig x) w (embedConfig y) := by
  induction h with
  | refl => exact ⟨_,.nil _⟩
  | @tail b c _ hs ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨a,ha,hf⟩ := hs
    exact ⟨_,hw.append (Run.single (List.mem_map.mpr ⟨⟨b.1,a,c.1⟩,ha,rfl⟩)
      ⟨rfl,rfl,(a.change_iff _ _).mp hf⟩)⟩

theorem path_reflect {w : List (Arc d)}
    (h : Run (G.map Edge.arc) (embedConfig x) w (embedConfig y)) :
    ReflTransGen (Step G) x y := by
  induction w generalizing x with
  | nil =>
    have he : embedConfig x = embedConfig y := by
      generalize embedConfig x = s, embedConfig y = t at *
      cases h
      rfl
    have e : x = y := Prod.ext (State.number_inj (congrArg Config.pc he)) (congrArg Config.stock he)
    rw [e]
  | cons a w ih =>
    cases h with
    | @cons _ z _ _ _ ha hf h =>
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
      have hs : x.1 = e.src := State.number_inj hf.1
      have hz : z = embedConfig (e.dst,z.stock) := Config.eq hf.2.1 (fun _ => rfl)
      have step : Step G x (e.dst,z.stock) := by
        refine ⟨e.op,?_,(e.op.change_iff _ _).mpr (hf.2.2)⟩
        rw [hs]
        exact he
      exact ReflTransGen.head step (ih (x := (e.dst,z.stock)) (by rwa [← hz]))

theorem ordinary_iff (G : Graph (Fin d)) :
    ReachesZero G ↔ Reachable (ordinaryInstance G) :=
  ⟨path_embed,fun ⟨_,h⟩ => path_reflect h⟩

theorem ordinary_lower_bound : OrdinaryLowerBound := by
  intro d hd L hL
  obtain ⟨G,hg,h⟩ := tape_lower_bound d hd L hL
  exact ⟨G,hg,fun w => (h w).trans (ordinary_iff _)⟩

theorem ordinary_transducer_lower_bound : OrdinaryTransducerLowerBound := by
  intro d hd L hL
  obtain ⟨G,hg,h⟩ := transducer_lower_bound d hd L hL
  exact ⟨G,hg,fun w => (h w).trans (ordinary_iff _)⟩

end VASS
