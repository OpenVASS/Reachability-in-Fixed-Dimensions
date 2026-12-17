import Proofs.Upper.SignedJob.Bound

/-! Read the stock from the prefix sums and the extra fees
from the total. Their two signs express equality on O. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping

variable {d n P D a b L h k B M : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s : ℝ} {i : Fin d} {l : Fin n}
    {K H : Type} [Fintype K] [Fintype H]
    {t : K → Fin n} {w : K → List (Arc d)} {μ ν : K → ℝ}
    {e : K → Timeline.Step n (Fin d) (Charges d P)}
    {f : Fin n → Stock d} {u : List (Arc d)} {Q : Quote (Fin d) (Charges d P)}

abbrev Full (S : Positions d n P) (t : K → Fin n) (w : K → List (Arc d))
    (μ : K → ℝ) (f : Fin n → Stock d) :=
  Retain.Represents S.letter Finset.univ (fun k => S.step Finset.univ (t k) (w k)) μ f

theorem Full.sum (hr : Full S t w μ f) (i : Fin d) :
    (List.ofFn f).sum i = ∑ k, μ k * liftRow (effect (w k)) i := by
  simpa [Positions.job,Positions.step,Job.stock] using
    hr.exit 0 0 S (⟨i,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d)))

theorem Full.stock (hr : Full S t w μ f) (D : ℕ) (O T : Finset (Fin d)) (x : Stock d) (h : ℕ) :
    (problem S D O T x).stock (fun k => option S O T (t k) (w k)) μ h =
      mask T (x+((List.ofFn f).take h).sum) := by
  funext i
  by_cases hi : i ∈ T
  · simpa [Positions.job,Positions.step,Job.stock,problem,option,mask_at,hi] using
      (hr.at_cut x 0 S h (⟨i,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d)))).symm
  simp [Job.stock,problem,option,mask_at,hi]

theorem Full.charges (hr : Full S t w μ f) (O T : Finset (Fin d)) :
    usage (fun k => option S O T (t k) (w k)) μ = Prices.charges S.letter O (List.ofFn f) := by
  funext j
  rcases j with j|i|i
  · exact congrFun hr.usage_eq.symm j
  · by_cases hi : i ∈ O <;> simp [usage,option,Prices.charges,mask_at,hi,hr.sum]
  by_cases hi : i ∈ O <;> simp [usage,option,Prices.charges,mask_at,hi,hr.sum,
    Finset.sum_neg_distrib]

theorem charges_le :
    charges I O q ≤ charges I O p ↔ Budget I p q ∧ ∀ i ∈ O, q.sum i = p.sum i := by
  constructor
  · intro h
    refine ⟨budget_iff.mpr (fun j => h (.inl j)),?_⟩
    intro i hi
    have hu := h (.inr (.inl i))
    have hl := h (.inr (.inr i))
    simp only [charges,Sum.elim_inr,Sum.elim_inl,Pi.neg_apply,mask_at,if_pos hi,
      neg_le_neg_iff] at hu hl
    exact le_antisymm hu hl
  rintro ⟨hb,he⟩ (j|i|i)
  · exact budget_iff.mp hb j
  · by_cases hi : i ∈ O <;> simp [charges,mask_at,hi,he]
  by_cases hi : i ∈ O <;> simp [charges,mask_at,hi,he]

theorem solvable (hv : S.Valid) (hshort : FL.ShortOffers S D)
    (hp : Ledger.Paid T x (List.ofFn S.old)) (O : Finset (Fin d)) :
    Solvable (problem S D O T x) := by
  obtain ⟨K,fi,⟨r⟩⟩ := FL.original_words hv hshort Finset.univ
  have hr : Full S r.time r.word r.weight S.old := r.represents
  refine ⟨K,fi,fun k => option S O T (r.time k) (r.word k),r.weight,?_,r.nonneg,?_,?_⟩
  · intro k
    exact ⟨r.word k,⟨r.graph (r.time k),r.subset _,r.short _,r.returned k,r.signs k⟩,rfl⟩
  · intro h _ i
    rw [hr.stock]
    have h₀ : (problem S D O T x).need h = 0 := by simp [Job.need,problem]
    rw [h₀,Pi.zero_apply,mask_at]
    split
    · rename_i hi
      exact hp _ (List.take_prefix ..) _ hi
    exact le_rfl
  rw [hr.charges]
  exact le_rfl

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
