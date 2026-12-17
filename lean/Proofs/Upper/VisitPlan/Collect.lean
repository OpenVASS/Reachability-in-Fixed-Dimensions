import Proofs.Upper.VisitPlan.Totals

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

@[simp] theorem spent_single_zero (I : Letter d P) : spent I [0] = 0 := by
  funext j
  rcases j with j|i|i <;> simp [spent,expense,Linear.Selection.variation,evaluate]

theorem collect (hp : Plan (S.job T x y) e μ) :
    ∃ f : Fin n → Stock d, (∀ t, S.offers t (f t) ∧ SameSigns (S.old t) (f t)) ∧
      Represents S.letter T e μ f := by
  classical
  choose w hw he using hp.legal
  let g (t : Fin n) (k : N) := if (e k).time = t then liftRow (effect (w k)) else 0
  let f (t : Fin n) := ∑ k, μ k • g t k
  have hs (t : Fin n) (k : N) : SameSigns (S.old t) (g t k) := by
    unfold g
    split
    · rename_i ht
      rw [← ht]
      exact (hw k).2
    exact fun _ => ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  have hf (t : Fin n) : SameSigns (S.old t) (f t) := sameSigns_sum (hs t) hp.nonneg
  have hc (k : N) (i : T) : liftRow (effect (w k)) i = (e k).change i :=
    congrArg (fun z => z.change i) (he k)
  have hb (k : N) (j : Fee d P) : spent S.letter [liftRow (effect (w k))] j = (e k).pay j :=
    congrArg (fun z => z.pay j) (he k)
  refine ⟨f,fun t => ⟨?_,hf t⟩,?_⟩
  · unfold f Positions.offers Travel.Offers
    apply Conic.sum
    intro k _
    apply Conic.scale _ (hp.nonneg k)
    unfold g
    split
    · rename_i ht
      subst t
      exact (hw k).offer
    exact Conic.zero _
  constructor
  · intro t i
    unfold f
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases ht : (e k).time = t <;> simp [g,ht,hc]
  · intro t j
    have hu := (hf t).spent_eq (s := μ) (hs t) rfl S.letter
    rw [← hu,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases ht : (e k).time = t <;> simp [g,ht,hb]
  intro t i
  have hu := (hf t).variation_eq (s := μ) (hs t) rfl
  change Linear.Selection.variation (f t) i = _
  rw [← hu,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases ht : (e k).time = t <;> simp [g,ht,hc,Linear.Selection.variation]

end Retain
end VASS.Ordinary.Raw.Terminal
