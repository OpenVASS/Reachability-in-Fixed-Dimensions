import Statements.VisitPlan
import Proofs.Upper.OrthantReturns.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {N U : Type} [Fintype N] [Fintype U] {S : Positions d n P}
    {l : Fin n} {j : Fee d P} {h : ℕ}
    {f : Fin n → Stock d} {g : N → List (Arc d)} {μ : N → ℝ}
    {e : N → Timeline.Step n T (Fee d P)} {o : Timeline.Step n T (Fee d P)}

/-- The effects and both kinds of charges of a simultaneous choice,
before using the cut constraints of the linear program. -/
structure Represents (I : Letter d P) (T : Finset (Fin d))
    (e : N → Timeline.Step n T (Fee d P)) (μ : N → ℝ) (f : Fin n → Stock d) : Prop where
  change : ∀ t (i : T), f t i =
    ∑ k, if (e k).time = t then μ k * (e k).change i else 0
  charge : ∀ t j, spent I [f t] j =
    ∑ k, if (e k).time = t then μ k * (e k).pay j else 0
  variation : ∀ t (i : T), |f t i| =
    ∑ k, if (e k).time = t then μ k * |(e k).change i| else 0

theorem Positions.accepts.offer {u : List (Arc d)} (h : S.accepts l u) :
    S.offers l (liftRow (effect u)) :=
  Conic.single ⟨u,h.1,rfl⟩

theorem Positions.Valid.consistent (hv : S.Valid) (hy : ∀ i ∈ T, 0 ≤ y i) :
    (S.job T x y).Consistent := by
  refine ⟨fun i => hy _ i.2,?_,?_⟩
  · rintro o ⟨w,hw,he⟩
    have hp := hv.includes _ _ hw.offer
    rw [← he]
    exact spent_nonneg (by simpa using hp)
  intro t i
  by_cases ht : t < n
  · let l : Fin n := ⟨t,ht⟩
    rcases le_total 0 (S.old l i) with h|h
    · left
      rintro o ⟨w,hw,he⟩ ho
      have ho' : o.time = l := Fin.ext ho
      rw [← he]
      exact (hw.2 i).1 (by rw [ho'];exact h)
    right
    rintro o ⟨w,hw,he⟩ ho
    have ho' : o.time = l := Fin.ext ho
    rw [← he]
    exact (hw.2 i).2 (by rw [ho'];exact h)
  exact .inl fun o _ e => (ht (e ▸ o.time.isLt)).elim

end Retain
end VASS.Ordinary.Raw.Terminal
