import Proofs.Upper.Reversible.Schedule

namespace VASS.Bounds.Within

open Ordinary Ordinary.Raw Ordinary.Raw.Reversible

variable {α : Type} {F : Family α} {g : α → ℕ}

theorem safety_bound (h : Within F g) :
    Within F (fun x => safety (g x)) :=
  h.add (((Within.const 1).add (((Within.const 1).add h).mul h)).mul h)

theorem depth_factor (h : Within F g) :
    Within F (fun x => depthFactor (g x)) :=
  ((Within.const 6).mul h).mul h

theorem end_factor (h : Within F g) :
    Within F (fun x => endFactor (g x)) :=
  h.add (h.depth_factor.mul h)

theorem mark_factor (h : Within F g) :
    Within F (fun x => markFactor (g x)) :=
  ((((Within.const 2).mul h.end_factor).add h).add (h.end_factor.mul h)).add h.depth_factor

theorem clipped_bound (h : Within F g) :
    Within F (fun x => clipped (g x)) := (h.add h.mark_factor).add (.const 1)

theorem sheet_norm (h : Within F g) :
    Within F (fun x => Raw.norm (g x)) :=
  (((h.add (h.mul h)).add (((Within.const 2).mul h).mul h)).add h.mark_factor).add
    (((((Within.const 2).mul h.end_factor).add h).add h).add h)

theorem length_factor (h : Within F g) :
    Within F (fun x => lengthFactor (g x)) := by
  have he := (Within.const 2).mul h.end_factor
  exact (he.add ((he.add (.const 1)).mul (h.add h))).add h

end VASS.Bounds.Within

namespace VASS.Ordinary.Raw.Reversible

open Rounding Journey

variable {d p q b t L B k N M D R : ℕ} {I : Type} [Fintype I]
    {C : I → List (Arc d)} {G H W T w u v : List (Arc d)}
    {x y z : Config d} {n m r : I → ℕ} {S : Finset (Fin d)}
    {J K : Journey d} {A E : End d} {P : Sheet d}

open Bounds

theorem budget (a : ℕ) :
    ∃ c, ∀ L,
      let k := elementary a L
      let b := safety k
      let B := elementary c L
      (markFactor b+1)*k ≤ B ∧ norm (clipped b) ≤ B ∧ lengthFactor b ≤ B := by
  have hk := (elementary_start (id : ℕ → ℕ)).elementary a
  have hb := hk.safety_bound
  obtain ⟨c,hc⟩ := (((hb.mark_factor.add (.const 1)).mul hk).add
    hb.clipped_bound.sheet_norm).add hb.length_factor
  refine ⟨c,?_⟩
  intro L k b B
  have : (markFactor b+1)*k + norm (clipped b) + lengthFactor b ≤ B := hc L
  exact ⟨by omega,by omega,by omega⟩

end VASS.Ordinary.Raw.Reversible
