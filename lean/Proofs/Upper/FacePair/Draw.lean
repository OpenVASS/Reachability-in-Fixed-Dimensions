import Proofs.Upper.FacePair.Tight

/-! Charge a multiple of a tight movement to either allowance.
Only rows with positive value on the movement require a deposit. -/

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

theorem pair_price (c : ℕ) :
    ∃ e, ∀ d P,
      let h := elementary c (d+2+columnBound d P)
      h ≤ elementary e (d+P)+2 ∧ (d*rowBound d P+2)*h ≤ elementary e (d+P)+2 := by
  let z (i : ℕ × ℕ) := i.1+i.2
  have h := elementary_start z
  have hd : Bounds.Within (elementaryFamily z) Prod.fst := h.lower (fun _ => Nat.le_add_right ..)
  have hp : Bounds.Within (elementaryFamily z) Prod.snd := h.lower (fun _ => Nat.le_add_left ..)
  have hr : Bounds.Within (elementaryFamily z) (fun i => rowBound i.1 i.2) :=
    (budget_bound hd hp).lower (fun _ => Nat.le_add_left ..)
  have ht := ((hd.add (.const 2)).add
    (hr.lower (fun i => rows_large i.1 i.2))).elementary c
  obtain ⟨e,he⟩ := ht.add (((hd.mul hr).add (.const 2)).mul ht)
  refine ⟨e,fun d P => ?_⟩
  have hh := (he (d,P)).trans (Nat.le_add_right _ 2)
  exact ⟨(Nat.le_add_right ..).trans hh,(Nat.le_add_left ..).trans hh⟩

theorem fee_cost (hx : travel Finset.univ [x] ≤ (n : ℝ)) (I : Letter d P) (i) :
    fees I i (allowance [x]) ≤ ((d*rowBound d P+2)*n : ℕ) := by
  have ha (j) : |x j| ≤ (n : ℝ) := by
    have h := (le_travel (Finset.mem_univ j) [x]).trans hx
    simpa [expense_cons,variation] using h
  rw [fees_allowance]
  push_cast
  exact (le_abs_self _).trans (spent_bound I ha (Nat.cast_nonneg _) i)

theorem pay_draw (hf : Face V (fees I) (allowance m) α (allowance [x]))
    (hp : I.admits p.sum) (hθ : 0 ≤ θ)
    (hc : ∀ i, fees I i (allowance [x]) ≤ (k : ℝ))
    (hh : ∀ i, α ≤ fees I i (allowance m) → θ*k ≤ fees I i (allowance p)) :
    Budget I p [θ • x] := by
  apply fees_below.mp
  intro i
  rw [show [θ • x] = scaled θ [x] from rfl,allowance_scaled hθ,map_smul,smul_eq_mul]
  rcases lt_or_ge (fees I i (allowance m)) α with h|h
  · rw [hf.2.2 i h,mul_zero]
    exact fees_nonneg hp i
  exact (mul_le_mul_of_nonneg_left (hc i) hθ).trans (hh i h)

theorem buy_pair (hz : Share V Z.older D (fees Z.cone) y (allowance m)
      (allowance Z.deposit) Z.credit Z.share Z.limit)
    (ht : T ⊆ D) (ha : α = gap V T y) (hα : 0 < α)
    (hc : ∀ x, I.admits x → Z.cone.admits x)
    (hb : rowBound d Z.width ≤ rowBound d P) (hp : I.admits p.sum)
    (hm : Budget Z.cone m p) (hd : Z.cone.admits Z.deposit.sum)
    (hi : IntegralChange x) (hf : Face V (fees I) (allowance p) α (allowance [x]))
    (hx : travel Finset.univ [x] ≤ (n : ℝ)) (hk : n ≤ k) (hl : (d*rowBound d P+2)*n ≤ k) :
    Draw V I Z m p α k x := by
  have he := outside_face hc hb hm hf
  have h₁ (i) := (fee_cost hx I i).trans (Nat.cast_le.mpr hl)
  refine ⟨hi,hx.trans (Nat.cast_le.mpr hk),hf,he,?_,?_⟩
  · intro θ σ hθ hσ hu
    have hs : I.admits (scaled σ p).sum := by
      rw [sum_scaled]; exact hp.scale hσ
    apply pay_draw hf hs hθ h₁
    intro i h
    rw [allowance_scaled hσ,map_smul,smul_eq_mul]
    exact hu.trans (mul_le_mul_of_nonneg_left h hσ)
  intro θ hθ hu
  apply pay_draw (k := k) he hd hθ
  · intro j
    obtain ⟨i,he⟩ := common_rows I Z.cone hc hb j
    rw [← he]
    exact h₁ _
  intro j hj
  subst α
  exact hu.trans (hz.covers T ht hα j hj)

end VASS.Ordinary.Raw.Terminal.Redemption
