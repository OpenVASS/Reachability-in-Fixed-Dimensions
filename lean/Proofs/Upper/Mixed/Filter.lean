import Statements.Mixed
import Proofs.Upper.Strip.Levels

/-! Trim the stored graph by potential floors for precisely those rows
that vanish on the new cycle hyperplane. The allowed readings can be
specified by a universal path test, avoiding rational endpoints. -/

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

open Linear Linear.Ordered

abbrev box (G : List (Arc d)) (i : Fin d) (B : ℕ) := Store.product G (Eliminate.unit i) B
abbrev up (i : Fin d) (B : ℕ) (x : Config d) := Store.liftConfig (Eliminate.unit i) B x

theorem return_to {A : Instance d} (h : A.stronglyConnected)
    (hp : A.control p) (hw : Walk A.graph p w q) : ReachControl A.graph q p := by
  apply Instance.traffic h _ hp
  induction hw with
  | nil => exact hp
  | cons ha _ ih => exact ih (.inr (.inr ⟨_,ha,.inr rfl⟩))

theorem parallel_paths (hj : Plane.Parallel G i j) (hr : ReachControl G q p)
    (hu : Walk G p u q) (hv : Walk G p v q) (he : effect u i = effect v i) :
    effect u j = effect v j := by
  obtain ⟨s,hs⟩ := hr
  have h := (cycleSpace G).sub_mem (closed_space (hu.append hs)) (closed_space (hv.append hs))
  have hz := hj _ h (by rw [Pi.sub_apply,liftRow,liftRow,effect_append,effect_append,he,sub_self])
  rw [Pi.sub_apply,sub_eq_zero,liftRow,liftRow,effect_append,effect_append] at hz
  exact add_right_cancel (show effect u j + effect s j = effect v j + effect s j by
    exact_mod_cast hz)

theorem height (h : Walk (box G i B) p w q) : value B q = value B p + effect w i := by
  simpa only [cost,Eliminate.pair_unit] using store_cost (List.Subset.refl _) h

theorem parallel_box (hs : J.instanceOf.stronglyConnected)
    (hx : J.start.stock i ≤ B) (hj : Plane.Parallel J.graph i j)
    (hu : Walk (box J.graph i B) (up i B J.start).pc u q)
    (hv : Walk (box J.graph i B) (up i B J.start).pc v q) :
    effect u j = effect v j := by
  have he := project_walk (List.Subset.refl _) hu
  have hp := project_walk (List.Subset.refl _) hv
  have hh : control B (up i B J.start).pc = J.start.pc := by
    apply control_pack
    simpa using hx
  rw [hh] at he hp
  have hr := return_to hs (p := J.start.pc) (.inl rfl) he
  have eq : effect u i = effect v i := by have := height hu;have := height hv;omega
  simpa only [projection] using parallel_paths hj hr he hp (by rw [projection,projection,eq])

def Permitted (G : List (Arc d)) (x : Config d) (i : Fin d) (B p : ℕ) :=
  ∀ w, Walk (box G i B) (up i B x).pc w p →
    ∀ j, Plane.Parallel G i j → 0 ≤ (x.stock j : ℤ) + effect w j

noncomputable def trim (G : List (Arc d)) (x : Config d) (i : Fin d) (B : ℕ) : List (Arc d) := by
  classical
  exact (box G i B).filter fun a => decide (Permitted G x i B a.dst)

theorem mem_trim : a ∈ trim G x i B ↔ a ∈ box G i B ∧ Permitted G x i B a.dst := by
  classical
  simp [trim]

theorem trim_sub : trim G x i B ⊆ box G i B := fun _ h => (mem_trim.mp h).1

theorem permitted (hs : J.instanceOf.stronglyConnected) (hx : J.start.stock i ≤ B)
    (hu : Walk (box J.graph i B) (up i B J.start).pc u p)
    (he : ∀ j, Plane.Parallel J.graph i j → 0 ≤ (J.start.stock j : ℤ) + effect u j) :
    Permitted J.graph J.start i B p := by
  intro w hw j hj
  rw [parallel_box hs hx hj hw hu]
  exact he j hj

end VASS.Ordinary.Raw.Exchange
