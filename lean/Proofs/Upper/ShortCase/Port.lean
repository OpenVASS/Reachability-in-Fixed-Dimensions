import Proofs.Upper.PortJoin.Model
import Proofs.Upper.Reversible.Schedule
import Statements.ShortCase

namespace VASS.Ordinary.Raw.Reward.Closed

open Rounding Chain Reversible
variable {d m L M N B D E F K H T X R U V p q r b : ℕ} {J : Journey d}
    {G W w u v f : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {σ : ℤ} {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y z a : Config d}

open Journey

def move (J : Journey d) (a : Config d) : Journey d :=
  ⟨J.graph,J.word,a,J.finish⟩

def replace (s : Schedule J K b)
    (he : a.pc = J.start.pc) (ha : ∀ i, clip (clipped b) J.start i ≤ a.stock i)
    (hc : Catalogue J.graph C) (hm : m ≤ K) (hs : single C ≤ K)
    (hw : Walk J.graph J.start.pc W J.finish.pc) (hl : W.length ≤ K) :
    Schedule (move J a) K b := by
  have hv : BoundUpdates J.graph b := fun _ h i => (s.updates _ h i).trans s.bound
  have hx := s.forward.relax s.entry (s.length.trans s.bound) hv s.silent
    (a := a.stock) (cut ha)
  have hy := marked s.left (a := a.stock) ha
  have h : atStock J.start a.stock = a := Config.eq he.symm fun _ => rfl
  rw [h] at hx hy
  exact ⟨m,C,s.tour,W,s.sites,s.start,s.finish,s.bound,s.length,s.updates,hc,hm,hs,
    show Tour J.graph a.pc s.tour by rw [he];exact s.tour_walk,s.tour_size,
    show Walk J.graph a.pc W J.finish.pc by rw [he];exact hw,hl,s.silent,
    show Prepared J.graph s.sites a.pc b s.start by rw [he];exact s.entry,
    s.exit,hx,s.reverse,hy,s.right⟩

theorem attach (hf : Flat J.graph J.start a D)
    (hv : BoundUpdates J.graph L) (hd : d ≤ L) (hD : L ≤ D)
    (hm : ∃ A : Model d, A.Realizes (move J a) M R) :
    ∃ A : Model d, A.Realizes J (schemeCost D+M) R := by
  classical
  obtain ⟨A,hA⟩ := Flat.realizes (J := ⟨J.graph,[],J.start,a⟩)
    hf (fun _ h i => (hv _ h i).trans hD) (hd.trans hD) le_rfl R
  obtain ⟨P,hP⟩ := hm
  exact ⟨_,hA.join hP⟩

end VASS.Ordinary.Raw.Reward.Closed
