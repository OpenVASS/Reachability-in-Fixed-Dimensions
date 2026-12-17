import Proofs.Upper.FaceResidual.Split

/-! The price of separating the residual is elementary before
inserting the bound on the number of cut visits. -/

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

namespace Charge

theorem separate (hc : Subcones J cs)
    (h : SignedBlend Visit.letter Letter.generates k cs p) (hr : ∀ i ∈ R, p.sum i = 0) :
    Split J Λ k R cs p := by
  induction h with
  | small ha hi hb => exact small hc ha hi hb hr
  | @scale p α ha h ih =>
    rcases ha.eq_or_lt with e|ha
    · subst α
      apply small hc (h.assigned.scale (le_refl 0)) _ _ hr
      · intro v hv
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
        rw [zero_smul]
        exact .zero
      rw [weighted_travel (le_refl 0),zero_mul]
      exact Nat.cast_nonneg _
    have h' (i) (hi : i ∈ R) := hr i hi
    exact (ih (fun i hi => by
      simpa [Pi.smul_apply,ha.ne'] using h' i hi)).scale ha.le
  | @add p q t _ _ ht he hv ih ig =>
    have h₀ (i) (hi : i ∈ R) : p.sum i = 0 ∧ q.sum i = 0 := by
      have h := congrFun hv i
      simp only [variation,hr i hi,abs_zero,Pi.add_apply] at h
      have hl := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp h.symm
      exact ⟨abs_eq_zero.mp hl.1,abs_eq_zero.mp hl.2⟩
    exact (ih (fun i hi => (h₀ i hi).1)).add (ig (fun i hi => (h₀ i hi).2)) hc ht he

theorem size (c : ℕ) :
    ∃ e, ∀ d n P B, elementary c (d+n+columnBound d P)*Fintype.card (Fee d B) ≤
      elementary e (d+n+P+B) := by
  let z (i : ℕ × ℕ × ℕ × ℕ) := i.1+i.2.1+i.2.2.1+i.2.2.2
  have h := elementary_start z
  have hd : Bounds.Within (elementaryFamily z) Prod.fst := h.lower (by intro i;unfold z;omega)
  have hn : Bounds.Within (elementaryFamily z) (fun i => i.2.1) :=
    h.lower (by intro i;unfold z;omega)
  have hp : Bounds.Within (elementaryFamily z) (fun i => i.2.2.1) :=
    h.lower (by intro i;unfold z;omega)
  have hb : Bounds.Within (elementaryFamily z) (fun i => i.2.2.2) :=
    h.lower (by intro i;unfold z;omega)
  have hx := (budget_bound hd hp).lower
    (fun i => (rows_large i.1 i.2.2.1).trans (Nat.le_add_left ..))
  obtain ⟨e,he⟩ := (((hd.add hn).add hx).elementary c).mul
    ((budget_bound hd hb).lower (fun _ => Nat.le_add_right ..))
  exact ⟨e,fun d n P B => he (d,n,P,B)⟩

theorem bill_le (ha : 0 ≤ α) (hp : Budget J m p)
    (ht : ∀ i ∈ Λ, fees J i (allowance m) < α) :
    bill J Λ p ≤ Fintype.card (Fee d B)*α := by
  have h : bill J Λ p ≤ ∑ _i ∈ Λ, α :=
    Finset.sum_le_sum (fun i hi => ((fees_below.mpr hp) i).trans (ht i hi).le)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) ha)

theorem keep_silent (h : Preserves p q) (hz : ∀ v ∈ p, v i₀ = 0) :
    ∀ v ∈ q, v i₀ = 0 := by
  have he : expense p i₀ = 0 := by
    clear h
    induction p with
    | nil => rfl
    | cons v p ih =>
      rw [expense_cons,Pi.add_apply,ih (fun _ h => hz _ (List.mem_cons_of_mem _ h)),add_zero]
      exact abs_eq_zero.mpr (hz _ List.mem_cons_self)
  exact Residual.silent (le_antisymm ((h.2 _).trans he.le) (expense_nonneg _ _))

end Charge

end VASS.Ordinary.Raw.Terminal.Redemption
