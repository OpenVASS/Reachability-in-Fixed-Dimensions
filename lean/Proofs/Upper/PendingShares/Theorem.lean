import Proofs.Upper.PendingShares.Client

/-! The previous discrepancies are paid for by the previous
fractions. The next client's allowance is therefore intact at
the join. The same argument applies inside a later piece. -/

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

theorem empty_reservation (hz : Z.Ready G A V T x a b m L) :
    Z.Settles V T [] [] := by
  exact ⟨[],[],[],[],⟨hz.grant.subset,.nil,.nil,.refl _⟩,
    unused_budget hz.funds,by simp,by simpa using mul_nonneg hz.grant.fraction.1.le hz.grant.credit⟩

namespace Pending

theorem ordinary (h : Z.Settles V T p q) (hp : Ledger.Paid T x q)
    (funds : List (Sponsor d P)) (hδ : 0 ≤ δ) : Pending Z V T funds δ x p q := by
  obtain ⟨u,hu,he⟩ := Outlay.original T funds hδ
  refine ⟨hp.mono ?_,_,hu,h.right he⟩
  intro i _
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg hδ (buffer_nonneg funds i))

theorem bounds (h : Pending Z V T funds δ x p q) (hi : i₀ ∈ T) :
    |q.sum i₀ - p.sum i₀| ≤ δ*buffer funds i₀ := by
  obtain ⟨u,hu,he⟩ := h.settle
  have h₁ := (he.account.on_tests hi).1
  rw [List.sum_append,List.sum_append,sum_scaled,Pi.add_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul] at h₁
  rw [show q.sum i₀ - p.sum i₀ = δ*(deposits funds).sum i₀ - u.sum i₀ by
    linarith only [h₁],abs_sub_comm]
  exact hu.total hi

theorem more_stock (h : Pending Z V T funds δ x p q) (hδε : δ ≤ ε) :
    Ledger.Paid T (x+ε • buffer funds) q := by
  apply h.paid.mono
  intro i _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hδε (buffer_nonneg funds i))

theorem append (h : Pending (Z.part α) V T funds δ x p q)
    (h' : Pending (Z.part β) V T funds ε (x+p.sum) p' q')
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Pending (Z.part (α+β)) V T funds (δ+ε) x (p++p') (q++q') := by
  refine ⟨(h.more_stock (le_add_of_nonneg_right hε)).append (h'.paid.mono ?_),?_⟩
  · intro i hi
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul]
    linarith only [(abs_le.mp (h.bounds hi)).1]
  obtain ⟨u,hu,he⟩ := h.settle
  obtain ⟨v,hv,he'⟩ := h'.settle
  obtain ⟨w,hw,ht⟩ := hu.together hv
  refine ⟨_,ht,?_⟩
  have hh := he.merge hα hβ he'
  refine (hh.coarsen ((Payment.interchange ..).trans
    ((Preserves.refl _).append hw.preserves))).transfer ?_
  exact ((Preserves.refl _).append (split_allowance hδ hε _)).trans (Payment.interchange ..)

theorem widen (h : Pending Z V T funds δ x p q) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) :
    Pending Z V T funds ε x p q := by
  refine ⟨h.more_stock hδε,?_⟩
  obtain ⟨u,hu,he⟩ := h.settle
  obtain ⟨v,hv,he'⟩ := Outlay.original T funds (sub_nonneg.mpr hδε)
  obtain ⟨w,hw,ht⟩ := hu.together hv
  rw [add_sub_cancel] at ht
  refine ⟨_,ht,?_⟩
  have hh := he.right he'
  rw [List.append_assoc,List.append_assoc] at hh
  apply (hh.coarsen ((Preserves.refl _).append hw.preserves)).transfer
  apply (Preserves.refl _).append
  simpa using split_allowance hδ (sub_nonneg.mpr hδε) (deposits funds)

end Pending

theorem pending_shares : PendingShares :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => Pending.client,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ hδ hε hα hβ h h' => h.append h' hδ hε hα hβ,
   fun _ _ _ _ _ _ _ _ h _ hi => h.bounds hi⟩

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
