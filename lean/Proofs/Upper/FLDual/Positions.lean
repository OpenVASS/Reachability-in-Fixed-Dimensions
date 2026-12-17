import Proofs.Upper.FLDual.Original
import Proofs.Upper.FLDual.Theorem
import Proofs.Upper.VisitPlan.Theorem
import Proofs.Upper.VisitBudget.Pay
import Proofs.Upper.TimedPrices.Enlarge

/-! Finite options at the original positions realize alternatives of FL.
New options enter at weight zero for the old-plan charge. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Matrix Travel VASS.Linear VASS.Linear.Ordered VASS.Linear.Ledger VASS.Linear.Timeline Retain

variable {d n P D : ℕ} {S : Positions d n P} {T R : Finset (Fin d)} {x : Stock d}
    {K U Q : Type} [Fintype K] [Fintype U] [Fintype Q]

def testedRows (T R : Finset (Fin d)) : Finset T := Finset.univ.filter fun i => i.val ∈ R

theorem testedRows_map (hR : R ⊆ T) :
    (testedRows T R).map ⟨Subtype.val,Subtype.val_injective⟩ = R := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp hj).2
  intro hi
  exact Finset.mem_map.mpr ⟨⟨i,hR hi⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

omit [Fintype U] [Fintype Q] in
theorem cutMass_eq_reading {e : K → VASS.Linear.Timeline.Step n T (Fee d P)} {μ : K → ℝ} {f : Fin n → Stock d}
    (hr : Represents S.letter T e μ f) (hR : R ⊆ T) (y : Stock d) (h : Fin (n+1)) :
    cutMass (S.job T x y) e μ (testedRows T R) h = reading R x f h := by
  conv_rhs => rw [reading,mass,← testedRows_map hR,Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => (hr.at_cut x y S h i).symm

omit [Fintype U] [Fintype Q] in
theorem alternative_of_plan (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old)) (hR : R ⊆ T)
    {e : K → VASS.Linear.Timeline.Step n T (Fee d P)} {μ : K → ℝ}
    (h : Plan (S.job T x (x+(List.ofFn S.old).sum)) e μ)
    (he : (S.job T x (x+(List.ofFn S.old).sum)).stock e μ n =
      (S.job T x (x+(List.ofFn S.old).sum)).request) :
    ∃ f, Alternative S T x f ∧ ∀ t,
      cutMass (S.job T x (x+(List.ofFn S.old).sum)) e μ (testedRows T R) t = reading R x f t := by
  obtain ⟨f,hf,hr⟩ := collect h
  refine ⟨f,⟨fun j => (hf j).1,budget_iff.mpr ?_,hr.paid h (fun i hi => hp.finish hi),?_⟩,
    fun t => cutMass_eq_reading hr hR _ t⟩
  · rw [hr.usage_eq]
    exact h.fees
  intro i hi
  have e' := congrFun he (⟨i,hi⟩ : T)
  rw [← hr.exit] at e'
  exact add_left_cancel e'

omit [Fintype Q] in
theorem Prices.restrict {Z : Job n T (Fee d P)} {v : K → VASS.Linear.Timeline.Step n T (Fee d P)} {w : U → VASS.Linear.Timeline.Step n T (Fee d P)}
    {μ : K → ℝ} {z : T → ℝ} {m : Fin (n+1) → T → ℝ} {a : Fee d P → ℝ} {b : ℝ}
    (h : Prices Z (Sum.elim v w) (extend U μ) z m a b) :
    Prices Z v μ z m a b ∧ ∀ u, 0 ≤ pairing z m a (w u) := by
  refine ⟨⟨h.cuts,h.fees,fun k => h.options (.inl k),?_⟩,fun u => h.options (.inr u)⟩
  have hs : stockGap Z (Sum.elim v w) (extend U μ) m = stockGap Z v μ m := by
    simp only [stockGap,stock_extend]
  have h' := h.charge
  rw [hs] at h'
  simpa [extend,Fintype.sum_sum_type] using h'

theorem OriginalWords.prices (w : OriginalWords S D T K) (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old))
    (hR : R ⊆ T) (time : U → Fin n) (word : U → List (Arc d))
    (hnew : ∀ u, S.accepts (time u) (word u)) (cuts : Q → Finset (Fin (n+1))) (b : ℝ)
    (hint : ∀ q h, h ∈ cuts q → h.val < n)
    (hfail : ∀ q, ¬ ∃ f, Alternative S T x f ∧ ∀ h ∈ cuts q, b ≤ reading R x f h) :
    let Z := S.job T x (x+(List.ofFn S.old).sum)
    ∃ z m a, Prices Z w.steps w.weight z m a (4 * Fintype.card Q * b) ∧
      (∀ u, 0 ≤ pairing z m a (S.step T (time u) (word u))) ∧
      ∀ q i, i ∈ testedRows T R → 4 ≤ ∑ h ∈ cuts q, m h i := by
  intro Z
  let e (u : U) := S.step T (time u) (word u)
  have hlegal (u) : Z.legal (e u) := ⟨word u,hnew u,rfl⟩
  obtain ⟨hplan,hexit⟩ := w.plan hp
  have hext := hplan.enlarge hlegal
  have hexit' : Z.stock (Sum.elim w.steps e) (extend U w.weight) n = Z.request := by
    rw [stock_extend]
    exact hexit
  have hfail' (q) : ¬ Holds Z (Sum.elim w.steps e) (testedRows T R) (cuts q) b := by
    rintro ⟨μ,hμ,hx,hr⟩
    obtain ⟨f,hf,hread⟩ := alternative_of_plan hp hR hμ hx
    exact hfail q ⟨f,hf,fun h hh => (hr h hh).trans_eq (hread h)⟩
  obtain ⟨z,m,a,hprices,hjumps⟩ := forced_low_prices Z (Sum.elim w.steps e) (extend U w.weight)
    (testedRows T R) cuts b hext hexit' hint hfail'
  exact ⟨z,m,a,hprices.restrict.1,hprices.restrict.2,hjumps⟩

end VASS.Ordinary.Raw.Terminal.Redemption.FL
