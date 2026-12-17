import Proofs.Upper.TrackTransform.Activation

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

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Track.load_suppress (X : Track d I J K O) (s : Span) (R₀ : ℕ → Finset O)
    (c : ℝ) (E : ℕ) : (X.suppress R₀ c).load s E ≤ X.load s E :=
  total_mono fun t _ => ((X t).move (-X.deduction R₀ t)).load_drop (R₀ t) (fun _ => c) E

theorem Track.cost_suppress (X : Track d I J K O) (s : Span) (R₀ : ℕ → Finset O)
    (c : ℝ) : X.cost s - (X.suppress R₀ c).cost s = X.exchange s (X.deduction R₀) := by
  rw [cost,cost,exchange,total,total,total,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  change (X t).cost - ((X t).move (-X.deduction R₀ t)).cost = _
  rw [Moment.cost_move,neg_dotProduct]
  ring

theorem Activation.cost (ha : Activation X G s U V R₀ c δ) (hx : Runs X G s U A b) (hd : 0 ≤ δ)
    (E : ℕ) : |X.cost s - (X.suppress R₀ c).cost s - X.ends G s U (X.deduction R₀)| ≤
        δ * X.load s E := by
  rw [Track.cost_suppress]
  exact hx.exchange_error hd (fun _ h => ha.small hd h) ha.moves E

theorem Activation.charge (ha : Activation X G s U V R₀ c δ) (hx : Runs X G s U A b) (hd : 0 ≤ δ)
    (E : ℕ) : |X.cost s - (X.suppress R₀ c).cost s| ≤ 2*δ*X.bill G s U E := by
  rw [Track.cost_suppress]
  exact hx.exchange_bound hd (fun _ h => ha.small hd h) ha.moves E

omit [Fintype I] [Fintype O] [Fintype K] in
theorem Activation.ends (ha : Activation X G s U V R₀ c δ) (hx : Follows X G s U) (hs : s.good)
    (hp : P ⊆ G.roots s U) (hr : ∀ t ∈ s.times, R₀ t ⊆ P) :
    X.ends G s U (X.deduction R₀) =
      pairing P (X.deduction R₀ s.last) (X s.last).output -
      pairing P (X.deduction R₀ s.lo) (X s.lo).input := by
  rw [← ha.moves.root_ends hx hs hp]
  symm
  apply sum_subset (hp.trans (G.roots_sub s U))
  intro i _ hi
  apply sum_eq_zero
  intro r h
  obtain ⟨hg,hu,_⟩ := mem_parts.mp h
  have h₁ : i ∉ R₀ r.last := fun h => hi (hr _ (hu.times hg.last_mem) h)
  have h₂ : i ∉ R₀ r.lo := fun h => hi (hr _ (hu.times hg.lo_mem) h)
  simp [Track.deduction,h₁,h₂]

theorem track_transform : TrackTransform := by
  intro d I J K O _ _ _ _ X G s U A b hx
  exact ⟨fun _ hz => ⟨hx.shift hz,rfl,rfl⟩,
    fun _ hc => ⟨hx.scale hc,X.cost_scale _ _,rfl⟩,
    fun _ _ _ _ ha hd => ⟨ha.runs hx hd,X.load_suppress ..,ha.cost hx hd _⟩⟩

end VASS.Ordinary.Travel.Pricing
