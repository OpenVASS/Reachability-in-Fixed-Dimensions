import Statements.MixedTask
import Proofs.Upper.MixedRoute.Five
import Proofs.Upper.OuterPorts.Active

/-! Actual sites for one scan. The threshold can grow with the
current data. Its complements are the remaining marks. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget Linear Linear.Ordered Linear.Grouping

namespace Job

variable {d b L X Y : ℕ} {j : Job d} {e : Entry}

theorem left (j : Job d) (L : ℕ) : j.inlet L ⊆ j.active :=
  fun _ h => (Finset.mem_filter.mp h).1

theorem right (j : Job d) (L : ℕ) : j.outlet L ⊆ j.active :=
  fun _ h => (Finset.mem_filter.mp h).1

theorem Valid.mono (hj : j.Valid e b L) (hx : L ≤ X) : j.Valid e b X := by
  unfold Valid at *
  cases g : j.tier <;> simp only [g] at hj
  · exact hj
  · obtain ⟨hu,hs,hd,hp,ha⟩ := hj
    exact ⟨hu.enlarge hx,hs,hd,hp,ha.imp_right fun h => ⟨h.1.enlarge hx,h.2⟩⟩
  exact ⟨hj.1.enlarge hx,hj.2⟩

theorem Event.mono (h : j.Event e L X) (hx : X ≤ Y) : j.Event e L Y := by
  rcases h with ⟨ht,⟨i,hi,he⟩|⟨i,hi,he⟩⟩ | ⟨ht,h⟩ | ⟨ht,h⟩ | ⟨ht,h⟩
  · exact .inl ⟨ht,.inl ⟨i,hi,he.trans hx⟩⟩
  · exact .inl ⟨ht,.inr ⟨i,hi,he.trans hx⟩⟩
  · exact .inr (.inl ⟨ht,h.mono hx⟩)
  · exact .inr (.inr (.inl ⟨ht,h.mono hx⟩))
  exact .inr (.inr (.inr ⟨ht,h.mono hx⟩))

theorem prepare (hj : j.Valid e b L) (ht : j.tier ≠ .original)
    (he : e.Fits L) (hx : L ≤ X) :
    (j.task e L).Valid L X ∧ dimension (j.task e L).space ≤ 5 := by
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
    simp only [task,g,if_true]
    exact ⟨⟨hu,hs,Outer.active_supported _,he.2.2.2,hp,j.left L,j.right L,h₁,h₂⟩,hd.le⟩
  | last =>
    simp only [g] at hj
    obtain ⟨hu,hs,hd⟩ := hj
    simp only [task,g,reduceCtorEq,if_false]
    exact ⟨⟨hu,hs,Outer.active_supported _,le_rfl,local_bound hu,j.left L,j.right L,h₁,h₂⟩,
      hd.le.trans (by decide)⟩

end Job

end VASS.Ordinary.Raw.Terminal.Mixed
