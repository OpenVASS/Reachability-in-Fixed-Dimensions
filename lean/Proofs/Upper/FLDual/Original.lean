import Statements.ForcedLows
import Proofs.Upper.VisitPlan.Original

/-! Per-position small graphs suffice for the original support. Their
returns also belong to the common problem on the full graph. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel VASS.Linear VASS.Linear.Ordered VASS.Linear.Ledger VASS.Linear.Timeline Retain

variable {d n P D : ℕ} {S : Positions d n P} {T : Finset (Fin d)}
    {x : Stock d} {K : Type} [Fintype K]

structure OriginalWords (S : Positions d n P) (D : ℕ) (T : Finset (Fin d)) (K : Type) [Fintype K] where
  graph : Fin n → List (Arc d)
  subset : ∀ t, graph t ⊆ S.graph
  short : ∀ t, (graph t).length ≤ D
  time : K → Fin n
  word : K → List (Arc d)
  returned : ∀ k, Return (graph (time k)) S.guard S.guard (marking (S.base (time k)))
    (S.base (time k)).pc (word k)
  signs : ∀ k, SameSigns (S.old (time k)) (liftRow (effect (word k)))
  weight : K → ℝ
  nonneg : 0 ≤ weight
  represents : Represents S.letter T (fun k => S.step T (time k) (word k)) weight S.old

noncomputable def OriginalWords.steps (w : OriginalWords S D T K) : K → VASS.Linear.Timeline.Step n T (Fee d P) :=
  fun k => S.step T (w.time k) (w.word k)

theorem OriginalWords.return_to_offers (w : OriginalWords S D T K) (t : Fin n)
    {u : List (Arc d)} (hu : Return (w.graph t) S.guard S.guard (marking (S.base t)) (S.base t).pc u) :
    S.offers t (liftRow (effect u)) :=
  Conic.single ⟨u,⟨hu.trace.mono (w.subset t),hu.legal,hu.zero⟩,rfl⟩

theorem OriginalWords.accepts (w : OriginalWords S D T K) (k : K) : S.accepts (w.time k) (w.word k) :=
  ⟨⟨(w.returned k).trace.mono (w.subset _),(w.returned k).legal,(w.returned k).zero⟩,w.signs k⟩

theorem original_words (hv : S.Valid) (hshort : ShortOffers S D) (T : Finset (Fin d)) :
    ∃ (K : Type) (fi : Fintype K), @Nonempty ( @OriginalWords d n P S D T K fi) := by
  choose G hG hsize hsame using hshort
  have ho (t : Fin n) := orthant_returns (G t) S.guard (S.base t).pc (marking (S.base t))
    (S.old t) (fun _ _ => Int.natCast_nonneg _) (hsame t ▸ hv.source t)
  choose m _ w s hw using ho
  let K := Σ t, Fin (m t)
  let μ : K → ℝ := fun k => s k.1 k.2
  let e : K → VASS.Linear.Timeline.Step n T (Fee d P) := fun k => S.step T k.1 (w k.1 k.2)
  have hr : Represents S.letter T e μ S.old := by
    constructor
    · intro t i
      have he := congrFun (hw t).2.2.2.1 i.val
      simp [K,μ,e,Positions.step,Fintype.sum_sigma,Finset.sum_ite_irrel]
      simpa [Finset.sum_apply] using he.symm
    · intro t j
      have he := congrFun ((hw t).2.2.2.2.2 S.letter) j
      simp [K,μ,e,Positions.step,Fintype.sum_sigma,Finset.sum_ite_irrel]
      simpa [Finset.sum_apply] using he.symm
    · intro t i
      have he := congrFun (hw t).2.2.2.2.1 i.val
      simp [K,μ,e,Positions.step,Fintype.sum_sigma,Finset.sum_ite_irrel]
      simpa [Finset.sum_apply,VASS.Linear.Selection.variation] using he.symm
  exact ⟨K,inferInstance,⟨⟨G,hG,hsize,fun k => k.1,fun k => w k.1 k.2,
    fun k => (hw k.1).2.1 k.2,fun k => (hw k.1).2.2.1 k.2,μ,fun k => (hw k.1).1 k.2,hr⟩⟩⟩

theorem OriginalWords.plan (w : OriginalWords S D T K) (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old)) :
    let y := x+(List.ofFn S.old).sum
    Plan (S.job T x y) w.steps w.weight ∧
      (S.job T x y).stock w.steps w.weight n = (S.job T x y).request := by
  intro y
  refine ⟨⟨fun k => ⟨w.word k,w.accepts k,rfl⟩,w.nonneg,?_,w.represents.usage_eq.ge⟩,?_⟩
  · intro h _ i
    unfold Job.need
    split
    · rename_i hh
      subst h
      exact le_of_eq (w.represents.exit x y S i)
    exact (hp _ (List.take_prefix h _) i i.2).trans_eq (w.represents.at_cut x y S h i)
  funext i
  exact (w.represents.exit x y S i).symm

end VASS.Ordinary.Raw.Terminal.Redemption.FL
