import Statements.PlacedStops
import Proofs.Upper.ResidueStops.Theorem
import Proofs.Upper.ProjectedPart.Join
import Proofs.Upper.ReleaseAccess.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d n k p q r L V h s U B E D S T : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W K F : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}
  {P : Portion d} {ps : List (Portion d)} {R : List (Arc d) → Site d → Prop}

namespace Register.Stops

theorem append (hu : Stops G p u q us R)
    (hv : Stops G q v r vs (fun w => R (u++w))) : Stops G p (u++v) r (us++vs) R := by
  induction hu with
  | nil => exact hv
  | edge ha _ ih => exact .edge ha (ih hv)
  | stop hp hy _ ih => exact .stop hp hy (ih hv)

theorem walk (h : Walk G p w q) : Stops G p w q [] R := by
  induction h generalizing R with
  | nil => exact .nil ..
  | cons ha _ ih => exact .edge ha ih

theorem placed (h : Placement G W F L x w y t)
    (hr : ∀ u v, w = u ++ v → ∀ Y : Site d, Y.guard = F →
      (∀ i, Y.old i = marking x i + effect u i) → R u Y) :
    Stops G x.pc w y.pc t R := by
  induction h generalizing R with
  | nil => exact .nil ..
  | @edge x y z a w t ha hf _ ih =>
    rw [hf.1]
    apply Stops.edge ha
    rw [← hf.2.1]
    apply ih
    intro u v he Y hy hm
    refine hr (a::u) v (by rw [he];rfl) Y hy ?_
    intro i
    rw [hm,effect_cons]
    change (y.stock i : ℤ) + _ = (x.stock i : ℤ) + _
    rw [hf.2.2,add_assoc]
  | stop _ _ _ hg hp hx _ ih =>
    exact .stop hp (hr [] _ rfl _ hg (by simp [hx])) (ih hr)

theorem along {a : Row d} (h : Placed G W L ps t) (hc : Portions G B p q a w F K ps)
    (hr : ∀ head P tail, ps = head ++ P::tail →
      ∀ u v, P.word = u ++ v → ∀ Y : Site d, Y.guard = P.guard →
      (∀ i, Y.old i = P.old i + effect u i) → R (inserted D T head ++ u) Y) :
    Stops G p (inserted D T ps) q t R := by
  induction h generalizing p a w F R with
  | nil =>
    cases hc
    exact .nil ..
  | @cons P x y ps t r hx hy hm ht _ ih =>
    cases hc with
    | cons hp hs =>
      have h₁ : Stops G P.start P.word P.finish t R := by
        rw [← hx,← hy]
        apply placed ht
        rw [hm]
        exact hr [] P ps rfl
      have h₂ : Stops G P.start (P.insert D T) P.finish t R := by
        simpa using h₁.append (walk (hp.loop.copies (D*T)))
      apply h₂.append
      apply ih hs
      intro head Q tail he u v hu Y hy' hm'
      have hh := hr (P::head) Q tail (by rw [he];rfl) u v hu Y hy' hm'
      rwa [inserted_cons,List.append_assoc] at hh

end Register.Stops
end VASS.Ordinary.Raw.Terminal
