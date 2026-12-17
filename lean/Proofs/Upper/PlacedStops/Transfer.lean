import Proofs.Upper.PlacedStops.Order

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d n k p q r L V h s U B E D S T : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W K F : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}
  {P : Portion d} {ps : List (Portion d)} {R : List (Arc d) → Site d → Prop}

namespace CheckList.Printed

variable {C : CheckList d}

theorem transfer (hc : C.Printed G x w y t D S)
    (hr : Relaxed G x.pc y.pc W F (marking x) (marking y) w T) :
    Relaxed C.graph C.start C.finish W F (marking x) (marking y) (bare C.script) T := by
  have he : (bare C.script).map (Travel.relabel C.project) = w := hc.word
  refine ⟨Register.script hc.route,hr.inside,?_,?_,?_⟩
  · intro i hi
    apply (relabel_hit (f := C.project)).mp
    rw [he]
    exact hr.hits i hi
  · intro u v hv i hi hb
    by_contra! hn
    have hh := hb.no_hit (hn.trans_le (Int.natCast_nonneg T))
    have hh' := before_of_missed ((relabel_hit (f := C.project)).not.mpr hh)
    have hu := hr.legal _ (v.map (Travel.relabel C.project))
      (by rw [← he,hv,List.map_append]) i hi hh'
    rw [effect_relabel] at hu
    exact hn.not_ge hu
  intro i hi hn
  have hh : ¬Reaches (marking x) w i T := by
    rw [← he,relabel_hit]
    exact hn
  have hh' := hr.small i hi hh
  rwa [← he,effect_relabel] at hh'

theorem same (hc : C.Printed G x w y t D S) : effect (bare C.script) = effect w :=
  (effect_relabel C.project (bare C.script)).symm.trans (congrArg effect hc.word)

end CheckList.Printed

theorem GuardedAt.project (f : ℕ → ℕ)
    (hr : GuardedAt A T (u.map (Travel.relabel f)) Y) : GuardedAt A T u Y := by
  intro i hi hn
  have hh := hr i hi (relabel_hit.not.mpr hn)
  rwa [effect_relabel] at hh

end VASS.Ordinary.Raw.Terminal
