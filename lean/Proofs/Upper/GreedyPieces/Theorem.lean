import Proofs.Upper.GreedyPieces.Charges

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

variable [DecidableEq O]

theorem greedy (X : Track d I J K O) (G : Layout O) (U : Finset O) (C : ℝ)
    (hs : s.good) (hp : P.Nonempty) (hf : ∀ t ∈ s.times, 0 ≤ φ t) :
    ∃ Λ n, Greedy X G s U P C φ Λ n := by
  obtain ⟨i,hi⟩ := hp
  refine Partition.build hs ?_
  intro t ht
  refine Or.inl ⟨i,hi,?_⟩
  intro a ha j hj u hu
  have he (k : ℕ) (hk : k ∈ (Span.mk t (t+1)).times) : k = t := by
    simp only [mem_times] at hk
    omega
  rw [he a ha,he j hj,he u hu,sub_self]
  exact div_nonneg (hf t ht) (sq_nonneg _)

theorem Greedy.rise (h : Greedy X G s U P C φ Λ n) (hx : Follows X G s U) (hp : P ⊆ G.roots s U)
    (hj : j+1 < n) (hi : i ∈ P) :
    ∃ t ∈ (Λ.more j).times,
      φ t / C^2 < (X (Λ.time (j+1))).price i - (X (Λ.time j)).price i := by
  by_contra! h'
  apply h.maximal _ hj
  refine Or.inl ⟨i,hi,?_⟩
  intro a ha u hu t ht
  have hr := h.more hj
  have he := (Λ.more_good j)
  have h₁ := hx.root_le (hp hi) (hr.times ha) (hr.times he.last_mem) (le_last ha)
  have h₂ := hx.root_le (hp hi) (hr.times he.lo_mem) (hr.times hu) (mem_times.mp hu).1
  exact (sub_le_sub h₁ h₂).trans (h' t ht)

theorem greedy_pieces : GreedyPieces := by
  intro d I J K O _ _ _ _ X G s U P A b C φ hx hp hp' hf
  obtain ⟨Λ,n,h⟩ := greedy X G U C hx.good hp' hf
  exact ⟨Λ,n,h,h.bill hx _,fun _ hj _ hi => h.rise hx.toFollows hp hj hi⟩

end VASS.Ordinary.Travel.Pricing
