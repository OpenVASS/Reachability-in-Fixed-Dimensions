import Proofs.Upper.WindowCost.Clip

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}
    {α β ω : ℝ} {u₂ n₀ j₀ j₃ : ℕ} {χ ψ : ℕ → ℝ}

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

namespace Pieces

theorem window_height (h : Pieces X G s U P A m C B L₀ φ Λ n) (hl : l < j) (hj : j ≤ n) :
    X.height (Λ.band l j) P ≤ Λ.heights X P l j := by
  have h₁ (a) (ha : a ∈ Ico l j) : X.height (Λ.piece a) P ≤ Λ.heights X P l j :=
    single_le_sum (f:=fun i => X.height (Λ.piece i) P)
      (fun _ hi => (h.run ((mem_Ico.mp hi).2.trans_le hj)).height_nonneg _) ha
  refine Track.height_le (Λ.good hl)
    ((X.start_le (Λ.valid l) P).trans (h₁ _ (mem_Ico.mpr ⟨le_rfl,hl⟩))) ?_
  intro t ht
  obtain ⟨a,ha,ht⟩ := Cuts.locate ht
  exact (X.output_le ht P).trans (h₁ _ ha)

theorem window_cost (h : Pieces X G s U P A m C B L₀ φ Λ n) (hj : j ≤ n) (hr : r.inside (Λ.band l j)) :
    max (X.cost r) 0 ≤ Λ.costs X G U P A.precision B l j := by
  apply max_le
  · rw [← Cuts.cost X hr]
    apply sum_le_sum
    intro i hi
    exact (le_max_left ..).trans (h.price ((mem_Ico.mp hi).2.trans_le hj)
      (clip_left (Λ.piece i) r))
  exact sum_nonneg fun _ hi => h.nonneg ((mem_Ico.mp hi).2.trans_le hj)

theorem window (h : Pieces X G s U P A m C B L₀ φ Λ n) (hl : l < j) (hj : j ≤ n) :
    Window X G (Λ.band l j) U P A.precision
      (Λ.bills X G (U \ P) A.precision l j) (Λ.heights X P l j)
      (Λ.costs X G U P A.precision B l j) := by
  have hr := h.runs.regular.sub (h.greedy.band hj l) (sdiff_subset (t:=P))
  exact ⟨Λ.good hl,Cuts.bill hr X _,h.window_height hl hj,fun _ => h.window_cost hj⟩

theorem total_budget (h : Pieces X G s U P A m C B L₀ φ Λ n) :
    Λ.costs X G U P A.precision B 0 n =
      2*B*((P.card:ℝ)*Λ.heights X P 0 n + Λ.bills X G (U \ P) A.precision 0 n) + X.cost s := by
  simp only [Cuts.costs,Cuts.heights,Cuts.bills,Track.costBound,Track.basic,
    sum_add_distrib,← mul_sum,Track.cost,Λ.sum,h.greedy.cover]

theorem attained (h : Pieces X G s U P A m C B L₀ φ Λ n) (hj : j+1 < n) :
    ∃ t ∈ (Λ.band j (j+2)).times, stock P (X t).output = X.height (Λ.piece (j+1)) P := by
  rcases X.height_taken (Λ.valid (j+1)) P with he|⟨t,ht,he⟩
  · let t := (Λ.piece j).last
    have ht : t ∈ (Λ.piece j).times := (Λ.valid j).last_mem
    have h₀ : t+1 = Λ.time (j+1) := (Λ.valid j).end_eq
    have h₁ : t ∈ s.links := mem_links.mpr ⟨(mem_times.mp
      ((h.greedy.piece (Nat.lt_of_succ_lt hj)).times ht)).1,by
        rw [h₀,← h.greedy.hi]
        exact Λ.sorted hj⟩
    refine ⟨t,(Λ.piece_sub le_rfl (by omega : j < j+2)).times ht,?_⟩
    rw [h.runs.toFollows.stock_match h.root h₁,h₀]
    exact he
  exact ⟨t,(Λ.piece_sub (Nat.le_succ j) (Nat.lt_succ_self (j+1))).times ht,he⟩

end Pieces

end VASS.Ordinary.Travel.Pricing
