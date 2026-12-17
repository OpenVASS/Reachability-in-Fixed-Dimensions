import Proofs.Upper.Mixed.Points
import Proofs.Upper.LineBound.Support

/-! On a graph supported by a run, both routes to a fixed control differ
by elements of the cycle space, even if the control is not recurrent. -/

namespace VASS.Ordinary.Raw.Terminal.Support

open Plane Store Exchange Linear Linear.Ordered
variable {d p q r b t L M N T B Q K n m E : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

structure Supported (J : Journey d) : Prop where
  run : Run J.graph J.start J.word J.finish
  covered : J.graph ⊆ J.word

theorem Supported.related (hs : Supported J)
    (hu : Walk J.graph J.start.pc u p) (hv : Walk J.graph J.start.pc v p) :
    Line.Related J.graph u v := by
  obtain ⟨c,b,z,he,hc,rfl⟩ := visited hs.run hs.covered ⟨_,hu⟩
  have hr {w} (hw : Walk J.graph J.start.pc w z.pc) : Line.Related J.graph w c :=
    Line.travel hs.run.walk hc.walk he hs.covered hw (.nil _) (g := J.word) rfl
  exact (hr hu).trans (hr hv).symm

theorem Supported.parallel (hs : Supported J) (hj : Plane.Parallel J.graph i j)
    (hu : Walk J.graph J.start.pc u p) (hv : Walk J.graph J.start.pc v p)
    (he : effect u i = effect v i) : effect u j = effect v j := by
  have hz := hj _ (hs.related hu hv).mem (by rw [Pi.sub_apply,liftRow,liftRow,he,sub_self])
  rw [Pi.sub_apply,sub_eq_zero,liftRow,liftRow] at hz
  exact_mod_cast hz

theorem Supported.box (hs : Supported J)
    (hx : J.start.stock i ≤ B) (hj : Plane.Parallel J.graph i j)
    (hu : Walk (Exchange.box J.graph i B) (up i B J.start).pc u q)
    (hv : Walk (Exchange.box J.graph i B) (up i B J.start).pc v q) :
    effect u j = effect v j := by
  have he := project_walk (List.Subset.refl _) hu
  have hp := project_walk (List.Subset.refl _) hv
  rw [principal hx] at he hp
  have eq : effect u i = effect v i := by have := height hu; have := height hv; omega
  simpa only [projection] using hs.parallel hj he hp (by rw [projection,projection,eq])

theorem Supported.upgrade (hs : Supported J) (hx : J.start.stock i ≤ B)
    (hu : Walk (Exchange.box J.graph i B) (up i B J.start).pc u p)
    (hw : Walk (Exchange.box J.graph i B) p w q)
    (he : ∀ s t, w = s ++ t → ∀ j, Plane.Parallel J.graph i j →
      0 ≤ (J.start.stock j : ℤ) + effect u j + effect s j) :
    w ⊆ trim J.graph J.start i B := by
  intro a ha
  obtain ⟨s,t,rfl,hh,_⟩ := hw.at_source ha
  have h := hw.subset ha
  refine mem_trim.mpr ⟨h,?_⟩
  intro v hv j hj
  rw [hs.box hx hj hv (hu.append (hh.append (.single h))),effect_append,← add_assoc]
  exact he (s ++ [a]) t (by simp) j hj

theorem Supported.actual (hs : Supported J) (hx : J.start.stock i ≤ B)
    (hw : Run (Exchange.box J.graph i B) (up i B J.start) w y) :
    Run (trim J.graph J.start i B) (up i B J.start) w y := by
  apply hw.restrict
  apply hs.upgrade hx (.nil _) hw.walk
  rintro s t rfl j _
  obtain ⟨z,hz,_⟩ := hw.cut
  rw [effect_nil,add_zero]
  exact (hz.effect_eq j).symm ▸ Int.natCast_nonneg (z.stock j)

end VASS.Ordinary.Raw.Terminal.Support
