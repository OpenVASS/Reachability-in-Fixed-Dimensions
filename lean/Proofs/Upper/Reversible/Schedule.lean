import Proofs.Upper.Reversible.Restore

namespace VASS.Ordinary.Raw.Reversible

open Rounding Journey

variable {d p q b t L B k N M D R : ℕ} {I : Type} [Fintype I]
    {C : I → List (Arc d)} {G H W T w u v : List (Arc d)}
    {x y z : Config d} {n m r : I → ℕ} {S : Finset (Fin d)}
    {J K : Journey d} {A E : End d} {P : Sheet d}

structure Schedule (J : Journey d) (k b : ℕ) where
  count : ℕ
  cycles : Fin count → List (Arc d)
  tour : List (Arc d)
  path : List (Arc d)
  sites : Finset (Fin d)
  start : End d
  finish : End d
  bound : k ≤ b
  length : J.graph.length ≤ k
  updates : BoundUpdates J.graph k
  catalogue : Catalogue J.graph cycles
  number : count ≤ k
  single : Rounding.single cycles ≤ k
  tour_walk : Tour J.graph J.start.pc tour
  tour_size : tour.length ≤ k
  walk : Walk J.graph J.start.pc path J.finish.pc
  path_size : path.length ≤ k
  silent : ∀ i ∉ sites, Silent J.graph i
  entry : Prepared J.graph sites J.start.pc b start
  exit : Prepared (back J.graph) sites J.finish.pc b finish
  forward : Affordable J.graph sites J.start start
  reverse : Affordable (back J.graph) sites J.finish finish
  left : Marks sites J.start start (markFactor b)
  right : Marks sites J.finish finish (markFactor b)

namespace Schedule

variable (s : Schedule J k b)

def data := sheet J.start J.finish s.sites s.start s.finish s.cycles s.path (clipped b)

theorem valid (h : norm (clipped b) ≤ B) : s.data.Size B := by
  have hk : k ≤ clipped b := s.bound.trans (by unfold clipped;omega)
  exact sheet_size (s.length.trans hk) (fun _ e i => (s.updates _ e i).trans hk)
    s.catalogue (s.number.trans hk) s.walk (s.path_size.trans hk) h

theorem holds {n : Fin s.count → ℕ} (h : Balance s.cycles s.path J.start J.finish n) :
    s.data.Equations J.start.stock J.finish.stock n := by
  intro i
  refine ⟨min_le_left ..,min_le_left ..,?_⟩
  dsimp only [data,sheet]
  rw [read_values]
  exact h i

theorem restore (a e : Stocking d) (n : Fin s.count → ℕ)
    (he : s.data.Equations a e n) (hN : 0 < N) (hn : Enough s.cycles n k b N) :
    Connects J a e (lengthFactor b*N) := by
  have hl := s.length.trans s.bound
  have hv : BoundUpdates J.graph b := fun _ h i => (s.updates _ h i).trans s.bound
  have hf := s.forward.relax s.entry hl hv s.silent (a := a)
    (cut (fun i => (he i).1))
  have hg := s.reverse.relax s.exit (by rw [back_length];exact hl) (Travel.reverse_update hv)
    (fun i hi => (s.silent i hi).reverse) (a := e) (cut (fun i => (he i).2.1))
  have ha := marked s.left (a := a) (fun i => (he i).1)
  have hb := marked s.right (a := e) (fun i => (he i).2.1)
  have hh : Balance s.cycles s.path (atStock J.start a) (atStock J.finish e) n := by
    intro i
    rw [← read_values]
    exact (he i).2.2
  exact execute s.catalogue hv s.bound s.tour_walk s.tour_size s.walk s.path_size s.single
    s.entry s.exit hf hg ha hb hN hh hn

end Schedule
end VASS.Ordinary.Raw.Reversible
