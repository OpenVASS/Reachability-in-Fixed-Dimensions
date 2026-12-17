import Proofs.Upper.DonorClose.Rebook

/-! Authorize the donor section with one cumulative peak.
Every donor uses just one actual site. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}

variable {E F' : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d} {U₀ : ℕ}

open Linear.Selection
variable {J : Letter d B} {a₀ b₀ c₀ θ γ : ℝ} {v₀ w₀ : Allowance d}
variable {Λ : Finset (Fee d B)} {X' : ℕ} {es' : List (Visit d P)}
variable {vs us fs gs : List (Visit d P)} {k₀ e₀ K₁ K₂ E₁ E₂ E₃ : ℕ}
    {m₁ m₂ u₁ u₂ v₁ v₂ : List (Stock d)} {Ω : Finset (Letter d P)}
variable {bs : List (Visit d P)} {r₀ z₁ z₂ : Stock d}
    {m₀ p₀ q₀ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {r₃ B₀ s₀ M₀ U₁ K₃ A₀ : ℝ} {Z₀ : Reservation d}

namespace Plain

variable {debt : Sponsor d P} {funds : List (Sponsor d P)} {y₁ y₂ : Stock d}
variable {zs ys ts as' bs' : List (Site d)} {Y₀ Y₁ : Site d}

theorem PendingService.donor
    (hs : PendingService G A Z V T funds δ x a F.first (moves us) M h k)
    (hv : Visits G A F.first (b+1) (F::ds)) (ht : AllRaised G A h F.last)
    (hfind : ∀ E ∈ cs, ∃ Y ∈ F::ds, Y.letter = E.letter) (hd : Donors (F::ds) funds)
    (hc : Changes T cs us p) (hp : Ledger.Paid T x (moves (cs++F::ds)))
    (hm : P+visitCap d P P ≤ M) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    Z.Serves G A V T x a b M h (k+(F::ds).length) (moves (cs++F::ds)) := by
  obtain ⟨w,hw,hn,he⟩ := hs
  obtain ⟨hq,ht',v,hv',hs⟩ := hd.returns he hδ hδ'
  obtain ⟨t,ha,hb,hpaid⟩ := close_returns hc hs hfind hp hq ht' hv'
  obtain ⟨ys,hy,hy'⟩ := visit_pools G A _ _ _ _ hv ht t ha
  refine ⟨w++ys,hw.append (hy.relax hm le_rfl),?_,?_⟩
  · rw [List.length_append,← List.length_map (as := ys) (f := Site.move),hy',
      ← List.Forall₂.length_eq ha]
    exact Nat.add_le_add_right hn _
  rw [List.map_append,hy']
  exact ⟨hb,hpaid⟩

theorem donor_close : DonorClose := by
  intro d P a b c j k L h G A Z V T x cs us ds F bs r δ hv ht hfind hd hc hp
    hl hL hδ hδ' hs
  apply (NestedWindows.relax hs PendingPlan.stable le_rfl (Nat.le_add_right _ (F::ds).length)
    le_rfl le_rfl).map
  intro M H hm hh hs'
  have ht' : AllRaised G A H F.last := fun _ hi => (ht _ hi).lower hh
  apply (hs'.donor hv ht' hfind hd hc hp (hL.trans hm) hδ hδ').relax le_rfl le_rfl
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos (hl.trans hm))) _

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
