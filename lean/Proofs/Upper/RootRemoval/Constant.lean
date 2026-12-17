import Proofs.Upper.RootRemoval.Root

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}
    {l u' : O → ℝ} {c : ℝ}
    {R₀ : ℕ → Finset O} {T : ℝ}

variable [DecidableEq O]

theorem Activation.constant (hb : ∀ a ∈ s.times, ∀ i ∈ P, |(X a).price i| ≤ δ) :
    Activation X G s U (U \ P) (fun _ => P) c δ where
  subset := sdiff_subset
  covers _ _ i hi := by simp at hi; tauto
  bound := hb
  shrinks _ _ _ _ _ := id
  opens _ _ _ _ _ h hn := False.elim (hn h)

theorem Track.deduction_pair (X : Track d I J K O) (P : Finset O) (t : ℕ) (y : O → ℝ) :
    pairing P (X.deduction (fun _ => P) t) y = pairing P (X t).price y :=
  pairing_eq (fun _ hi => if_pos hi) _

variable [Fintype O]

theorem Track.price_suppress (X : Track d I J K O) (R₀ : ℕ → Finset O) (c : ℝ) (t : ℕ) (i : O) :
    (X.suppress R₀ c t).price i = if i ∈ R₀ t then c else (X t).price i := by
  by_cases hi : i ∈ R₀ t <;> simp [suppress,Moment.drop,Moment.move,deduction,hi]

theorem Track.calm_suppress (X : Track d I J K O) (P : Finset O) (c : ℝ) (s : Span)
    (G : Layout O) (U : Finset O) (T : ℝ) :
    G.calm s (U \ P) (X.suppress (fun _ => P) c).rate T ↔ G.calm s (U \ P) X.rate T := by
  have h (i) (hi : i ∈ U \ P) : (X.suppress (fun _ => P) c).rate i = X.rate i := by
    ext a
    rw [rate,price_suppress,if_neg (mem_sdiff.mp hi).2]
    rfl
  exact ⟨fun ihi i hi => h i hi ▸ ihi i hi,fun hh i hi => by rw [h i hi]; exact hh i hi⟩

variable [Fintype I] [Fintype K]

theorem Track.constant_exchange (X : Track d I J K O) (hs : s.good) (hp : P ⊆ G.roots s U)
    (he : G.fixed s P (fun t => (X t).price)) (ht : t ∈ s.times)
    (hb : ∀ i ∈ P, |(X t).price i| ≤ ρ) :
    |X.exchange s (X.deduction (fun _ => P))| ≤ ρ * X.net G s P := by
  rw [exchange,total]
  simp only [dotProduct]
  rw [sum_comm,← sum_subset (subset_univ P),net,mul_sum]
  · refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
    have hw := (Layout.mem_roots.mp (hp hi)).2
    have hh (a) (ha : a ∈ s.times) :
        X.deduction (fun _ => P) a i = (X t).price i := by
      rw [deduction,if_pos hi]
      exact (he _ hi).eq hw ha ht
    rw [hs.parts_single hw,sum_singleton]
    simp_rw [sum_congr rfl (fun a ha => congrArg (· * (X a).change i) (hh a ha))]
    rw [← mul_sum,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb i hi) (abs_nonneg _)
  intro i _ hi
  simp [deduction,hi]

end VASS.Ordinary.Travel.Pricing
