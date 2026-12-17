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

theorem Positions.Valid.original (hv : S.Valid) (T : Finset (Fin d)) (x y : Stock d) :
    ∃ (N : Type) (_ : Fintype N) (e : N → Timeline.Step n T (Fee d P)) (μ : N → ℝ),
      (∀ k, (S.job T x y).legal (e k)) ∧ 0 ≤ μ ∧ Represents S.letter T e μ S.old := by
  have ho (t : Fin n) := orthant_returns S.graph S.guard (S.base t).pc (marking (S.base t))
    (S.old t) (fun _ _ => Int.natCast_nonneg _) (hv.source t)
  choose m _ w s hw using ho
  let N := Σ t, Fin (m t)
  let e : N → Timeline.Step n T (Fee d P) := fun k => S.step T k.1 (w k.1 k.2)
  let μ : N → ℝ := fun k => s k.1 k.2
  refine ⟨N,inferInstance,e,μ,?_,fun k => (hw k.1).1 k.2,?_⟩
  · intro k
    exact ⟨w k.1 k.2,⟨(hw k.1).2.1 k.2,(hw k.1).2.2.1 k.2⟩,rfl⟩
  constructor
  · intro t i
    have he := congrFun (hw t).2.2.2.1 i.val
    simp [N,μ,e,Positions.step,Fintype.sum_sigma,Finset.sum_ite_irrel]
    simpa [Finset.sum_apply] using he.symm
  · intro t j
    have he := congrFun ((hw t).2.2.2.2.2 S.letter) j
    simp [N,μ,e,Positions.step,Fintype.sum_sigma,Finset.sum_ite_irrel]
    simpa [Finset.sum_apply] using he.symm
  intro t i
  have he := congrFun (hw t).2.2.2.2.1 i.val
  simp [N,μ,e,Positions.step,Fintype.sum_sigma,Finset.sum_ite_irrel]
  simpa [Finset.sum_apply,Linear.Selection.variation] using he.symm

theorem Positions.Valid.solvable (hv : S.Valid) (hp : Ledger.Paid T x (List.ofFn S.old))
    (hy : ∀ i ∈ T, y i ≤ (x+(List.ofFn S.old).sum) i) : Solvable (S.job T x y) := by
  obtain ⟨N,fi,e,μ,he,hm,hr⟩ := hv.original T x y
  refine ⟨N,fi,e,μ,he,hm,fun h _ i => ?_,hr.usage_eq.ge⟩
  unfold Job.need
  split
  · rename_i hh
    subst h
    rw [← hr.exit]
    exact hy i i.2
  rw [← hr.at_cut]
  exact hp _ (List.take_prefix h _) i i.2

end Retain
end VASS.Ordinary.Raw.Terminal
