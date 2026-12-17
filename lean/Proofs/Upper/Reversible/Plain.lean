import Proofs.Upper.Reversible.Schedule

namespace VASS.Ordinary.Raw.Reversible

open Rounding Journey

variable {d p q b t L B k N M D R : ℕ} {I : Type} [Fintype I]
    {C : I → List (Arc d)} {G H W T w u v : List (Arc d)}
    {x y z : Config d} {n m r : I → ℕ} {S : Finset (Fin d)}
    {J K : Journey d} {A E : End d} {P : Sheet d}

theorem Neutral.enough (hr : Neutral C r k) (hs : single C ≤ k)
    (hb : safety k ≤ b) (hn : ∀ i, n i ≤ N) :
    Enough C (fun i => n i + rounds b N*(1+k)*r i) k b N := by
  refine ⟨fun i => ?_,sum_le hr hs (fun i => (hn i).trans (Nat.le_add_left ..))
    (fun _ => le_rfl) hb⟩
  exact (Nat.le_mul_of_pos_right _ (hr.pos i)).trans (Nat.le_add_left ..)

theorem Schedule.plain (s : Schedule J k b)
    {r n : Fin s.count → ℕ} (hr : Neutral s.cycles r k)
    (he : Balance s.cycles s.path J.start J.finish n)
    (hb : safety k ≤ b) (hs : norm (clipped b) ≤ B) (hl : lengthFactor b ≤ B) :
    s.data.Plain J B := by
  refine ⟨s.valid hs,⟨n,s.holds he⟩,?_⟩
  intro x y m N hn hm h
  let m' : Fin s.count → ℕ := fun i => m i + rounds b N*(1+k)*r i
  have ha : s.data.Equations x y m' := by
    intro i
    refine ⟨(hm i).1,(hm i).2.1,?_⟩
    have hg := (hm i).2.2
    dsimp only [data,sheet] at hg ⊢
    rw [read_values] at hg ⊢
    rw [hr.add]
    exact hg
  obtain ⟨u,hu,ht⟩ := s.restore x y m' ha hn (hr.enough s.single hb h)
  exact ⟨u,hu,ht.trans (Nat.mul_le_mul_right N hl)⟩

end VASS.Ordinary.Raw.Reversible
