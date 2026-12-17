import Statements.OuterGroups
import Proofs.Upper.SpanCatalogue.Support
import Proofs.Upper.MiddleList.Columns
import Proofs.Upper.Reported.Theorem
import Proofs.Upper.Potential.Theorem

/-! Group the reported visits using the catalogue fixed before the scan.
The visit count and the report size may enter the reading bound. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Chain Linear Linear.Ordered Linear.Grouping

variable {d l r L P M R E B U K X Y : ℕ} {F Z : Journey d}
  {A : Middle d} {T : Track d l} {I : Panel d l r} {H : Space d}
  {G w u v : List (Arc d)} {x y z : Config d} {f : Row d}
  {C : Finset (Stock d)} {S : Finset (Fin l)} {J V W : Finset (Fin d)}
  {s t : Chain d} {g : Fin l → Row d} {ρ : Fin l → Journey.Representatives d}

theorem reported_route {D : ℕ → Finset (Space d)} {m : Fin l → Fin r → ℕ}
    (hc : SpanCatalogue d P C D) (hl : LocalBound F P) (hf : Framed F I.stem.space L)
    (hp : Positive I.stem.space) (ha : A.Cut F W V X Y U)
    (he : cycleSpace A.core.graph = I.stem.space)
    (ht : T.Realizes F.graph A.first A.middle A.last I.stem.space P)
    (hr : I.Reported T.history M R E m g) :
    ∃ ρ, Journey.Route T.visit I.stem.space ρ g C (P*P) (L + F.graph.length*P)
      (price d l M R E P) := by
  obtain ⟨_,h⟩ := hf.used.offsets hl.1
  obtain ⟨u,hu,_,hx⟩ := h.levels hf.space hf.level
  have hpoint (k : Fin (l+1)) : liftMark (T.point k).stock - u (T.point k).pc ∈ I.stem.space := by
    induction k using Fin.induction with
    | zero =>
      rw [ht.first]
      exact hx _ _ ha.before_run
    | succ k ih => exact hu.run ih (ht.steps k)
  have levels (k : Fin l) : Journey.Levels (T.visit k).graph I.stem.space u
      (L + F.graph.length*P) := ⟨hu.bounded,fun a h => hu.edges a (ht.sub k h)⟩
  have hs := (hc.subgraph F hl _ (ha.core_data hf.used hf.space).sub).2.1
  rw [he] at hs
  have hcat := report_catalogue hr.prices hp (fun k => (levels k).effects)
    (fun k => (hc.subgraph F hl _ (ht.sub k)).1)
  refine ⟨fun _ => u,hs,hp,hr.prices.active,hcat.order,?_,hcat.listed,
    fun k => hl.small_effects (ht.sub k)⟩
  intro k
  have hstore := (hr.store k).1
  refine ⟨ht.run k,levels k,?_,fun j => (hr.prices.bound k j).trans (Nat.le_add_right ..),
    hstore.sign,?_⟩
  · rw [ht.start]
    exact hpoint _
  · intro a b z hsplit hw
    exact (hstore.box a b z hsplit hw).trans (Journey.store_budget (ht.length k))

end VASS.Ordinary.Raw.Terminal.Outer
