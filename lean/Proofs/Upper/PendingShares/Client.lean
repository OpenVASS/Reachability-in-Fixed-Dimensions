import Proofs.Upper.PendingShares.Returns

/-! A client takes a part of one specified pool. Intervening
pools can keep their original movements. -/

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

theorem Outlay.single (hmem : debt ∈ funds) (hδ : 0 ≤ δ)
    (hy : Sponsor.Returns T δ debt y)
    (hp : Preserves (p++scaled δ debt.visit.moves) (q++[y])) :
    ∃ u, Outlay T funds δ u ∧ Preserves (p++scaled δ (deposits funds)) (q++u) := by
  induction funds with
  | nil => simp at hmem
  | cons b bs ih =>
    rw [deposits_cons,append_scaled]
    rcases List.mem_cons.mp hmem with rfl|hh
    · obtain ⟨u,hu,he⟩ := Outlay.original T bs hδ
      refine ⟨_,.cons hy hu,?_⟩
      simpa only [List.append_assoc] using hp.append he
    obtain ⟨u,hu,he⟩ := ih hh
    refine ⟨_,.cons (b.untouched T hδ) hu,?_⟩
    refine ((Preserves.refl _).append (commute ..)).trans ?_
    rw [← List.append_assoc]
    refine (he.append (Preserves.single _)).trans ?_
    rw [List.append_assoc]
    exact (Preserves.refl _).append (commute ..)

theorem client_charge (hδ : 0 ≤ δ) (h₀ : 0 ≤ y)
    (hc : travel Finset.univ u + travel Finset.univ v ≤ ρ*γ)
    (h : ∀ i ∈ T \ R, ρ*γ ≤ δ*y i) :
    reserveCost T R u v ≤ δ • y := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,reserveCost,mask_apply]
  split
  · rename_i hi
    exact (add_le_add (le_travel (Finset.mem_univ _) _)
      (le_travel (Finset.mem_univ _) _)).trans (hc.trans (h _ hi))
  exact mul_nonneg hδ (h₀ i)

theorem return_discrepancy (h : Preserves (p++scaled δ m) (q++[y]))
    (he : |q.sum i₀ - p.sum i₀| ≤ α) :
    |y i₀ - δ*m.sum i₀| ≤ α := by
  have h₁ := congrFun h.1 i₀
  rw [List.sum_append,List.sum_append,List.sum_singleton,Pi.add_apply,Pi.add_apply,
    sum_scaled,Pi.smul_apply,smul_eq_mul] at h₁
  rw [show y i₀ - δ*m.sum i₀ = p.sum i₀ - q.sum i₀ by linarith only [h₁],abs_sub_comm]
  exact he

theorem client_one (hδ : 0 ≤ δ) (h : ∀ i ∈ T \ R, ρ*γ ≤ δ*debt.cap i)
    (he : (debt.pledge T δ γ ρ).Settles V R p q) (hp : Ledger.Paid R x q)
    (hf : FreeOrder (T \ R) x p) :
    Ledger.Paid T (x+δ • debt.cap) q ∧
      ∃ y, Sponsor.Returns T δ debt y ∧
        Preserves (p++scaled δ debt.visit.moves) (q++[y]) := by
  obtain ⟨f,g,u,v,hr,hb,hg,hc⟩ := he
  have h₀ := client_charge hδ debt.nonneg (u := u) (v := v) hc h
  have ha := (hr.paid hp hf).mono (y := x+δ • debt.cap)
    (fun i _ => add_le_add le_rfl (h₀ i))
  have hz := settle hr.balance (hb.2.trans (commute ..))
  refine ⟨ha,_,⟨?_,?_⟩,hz⟩
  · rw [List.sum_append,List.sum_singleton]
    exact hb.1.add (sum_admitted hg)
  intro i hi
  exact return_discrepancy hz ((hr.bounds hi).1.trans (h₀ i))

theorem Pending.client (hZ : Z.Settles V T [] []) (hmem : debt ∈ funds)
    (hδ : 0 ≤ δ) (h : ∀ i ∈ T \ R, ρ*γ ≤ δ*debt.cap i)
    (he : (debt.pledge T δ γ ρ).Settles V R p q) (hp : Ledger.Paid R x q)
    (hf : FreeOrder (T \ R) x p) : Pending Z V T funds δ x p q := by
  obtain ⟨ha,y,hy,hb⟩ := client_one hδ h he hp hf
  obtain ⟨u,hu,hp⟩ := Outlay.single hmem hδ hy hb
  refine ⟨ha.mono ?_,u,hu,by simpa using hZ.left hp⟩
  intro i _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (cap_le hmem i) hδ)

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
