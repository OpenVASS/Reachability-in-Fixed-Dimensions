import Statements.MixedPair
import Proofs.Upper.MixedRoute.Task
import Proofs.Upper.LastSupply.Chain

/-! Prepare the actual scan, including the marks at its two ports. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping Bounds

variable {d r b L K N P M U l n : ℕ} {F : Journey d} {H : Space d} {s : Chain d}
  {e : Entry} {j : Job d} {R : Journey d → Prop}

variable {X : ℕ}

theorem Valid.mono (hj : Valid r b R e L j) (hx : L ≤ X) : Valid r b R e X j := by
  unfold Valid at *
  cases g : j.tier <;> simp only [g] at hj
  · exact hj
  · obtain ⟨hu,hs,hd,hp,ha⟩ := hj
    exact ⟨hu.enlarge hx,hs,hd,hp,ha.imp_right fun h => ⟨h.1.enlarge hx,h.2⟩⟩
  exact ⟨hj.1.enlarge hx,hj.2.1,hj.2.2.1,hj.2.2.2.enlarge hx⟩

theorem Valid.prepare (hj : Valid r b R e L j) (ht : j.tier ≠ .original)
    (he : e.Fits L) (hx : L ≤ X) :
    (j.task e L).Valid L X ∧ dimension (j.task e L).space ≤ r+1 := by
  have h₁ (i : Fin d) (hi : i ∈ j.inlet L) : j.visit.start.stock i ≤ X :=
    (Finset.mem_filter.mp hi).2.trans hx
  have h₂ (i : Fin d) (hi : i ∈ j.outlet L) : j.visit.finish.stock i ≤ X :=
    (Finset.mem_filter.mp hi).2.trans hx
  unfold Valid at hj
  cases g : j.tier with
  | original => exact (ht g).elim
  | framed =>
    simp only [g] at hj
    obtain ⟨hu,hs,hd,hp,_⟩ := hj
    simp only [Job.task,g,if_true]
    exact ⟨⟨hu,hs,Outer.active_supported _,he.2.2.2,hp,j.left L,j.right L,h₁,h₂⟩,hd.le⟩
  | last =>
    simp only [g] at hj
    obtain ⟨hu,hs,hd,_⟩ := hj
    simp only [Job.task,g,reduceCtorEq,if_false]
    exact ⟨⟨hu,hs,Outer.active_supported _,le_rfl,local_bound hu,j.left L,j.right L,h₁,h₂⟩,
      hd.le.trans (by omega)⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
