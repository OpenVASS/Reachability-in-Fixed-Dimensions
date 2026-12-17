import Proofs.Upper.DonorClose.Returns

/-! The first retention leaves a surplus on every test. The
old debts can therefore be paid in any order, regardless of
the positions of the clients of the same donors. -/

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

theorem donor_rebook (hc : Changes T cs us p)
    (hs : Z.Settles V T (moves us++moves ds) (q++v))
    (ht : Preserves (p++v) t) :
    Z.Settles V T (moves (cs++ds)) (q++t) := by
  have h₁ := hs.right (Preserves.refl p)
  rw [List.append_assoc,List.append_assoc] at h₁
  refine (h₁.coarsen ((Preserves.refl _).append ((commute ..).trans ht))).transfer ?_
  rw [moves_append]
  apply (hc.account.append (Preserves.refl _)).trans
  rw [List.append_assoc]
  exact (Preserves.refl _).append (commute ..)

theorem close_returns (hc : Changes T cs us p)
    (hs : Z.Settles V T (moves us++moves ds) (q++v))
    (hfind : ∀ E ∈ cs, ∃ Y ∈ ds, Y.letter = E.letter)
    (hp : Ledger.Paid T x (moves (cs++ds))) (hq : Ledger.Paid T x q)
    (he : ∀ i ∈ T, q.sum i = (moves us).sum i) (hv : List.Forall₂ (PayAt T 1) ds v) :
    ∃ t, Assigned Visit.letter Letter.generates ds t ∧
      Z.Settles V T (moves (cs++ds)) (q++t) ∧ Ledger.Paid T x (q++t) := by
  classical
  let Ω := (cs.map Visit.letter).toFinset
  have hu : Greedy.Uses Visit.letter Ω cs :=
    fun F hf => List.mem_toFinset.mpr (List.mem_map.mpr ⟨F,hf,rfl⟩)
  have hf : Greedy.Full Visit.letter Ω ds := by
    intro I hi
    obtain ⟨E,hE,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact hfind E hE
  obtain ⟨_,t,_,_,ha,_,ht,hpaid⟩ := stock_ledger _ _ _ _ _ _ _ hu hf hc.debts
    (PayAt.assigned hv)
  rw [moves_append] at hp
  have h₀ := hpaid _ _ 0 (PayAt.paid hv hp.last) (fun i hi => by
    rw [expense_neg (fun z hz => hc.signs z hz i hi),Pi.zero_apply,mul_zero])
  refine ⟨t,ha,donor_rebook hc hs ht,hq.append (h₀.mono ?_)⟩
  intro i hi
  rw [add_zero,← hc.account.1,List.sum_append,← add_assoc,add_sub_cancel_right,
    Pi.add_apply,Pi.add_apply,he i hi]

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
