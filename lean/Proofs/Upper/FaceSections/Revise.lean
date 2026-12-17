import Proofs.Upper.FaceSections.Budget

/-! Add the extra payments at the original occurrences.
They vanish on the exact coordinates throughout both sections. -/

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

theorem paired_bill (hu : Together p u p') (hv : Together q v q') :
    Preserves ((p++q)++(u++v)) (p'++q') := by
  apply Preserves.trans _ (hu.preserves.append hv.preserves)
  constructor
  · simp only [List.sum_append];ac_rfl
  simp only [expense_append];exact le_of_eq (by ac_rfl)

theorem add_bill (h : Preserves t (u++v++w)) (hu : Together p u p')
    (hv : Together q v q') : Preserves (m++p++q++t) (m++p'++q'++w) := by
  apply ((Preserves.refl _).append h).trans
  have h' := ((Preserves.refl m).append (paired_bill hu hv)).append (.refl w)
  simpa only [List.append_assoc] using h'

theorem bill_travel (hu : Together p u p') (hv : Together q v q') :
    travel Finset.univ (p'++q') ≤ travel Finset.univ (p++q) + travel Finset.univ (u++v) := by
  rw [← travel_append]
  exact mass_le (fun i _ => (paired_bill hu hv).2 i)

theorem larger_fee (hd : E₁+E₂ ≤ E₃) :
    smallFee d n K₁ E₁ + E₂ ≤ smallFee d n K₁ E₃ := by
  unfold smallFee
  apply le_trans _ (Nat.mul_le_mul_right _ hd)
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _

theorem revised_price (ha : 0 ≤ α) (he : E₁+E₂ ≤ E₃)
    (hs : travel Finset.univ (p++q) ≤ smallFee d n K₁ E₁ * α)
    (hm : travel Finset.univ (m++p++q) ≤ ((requestCost d K₁ n+smallFee d n K₁ E₁:ℕ):ℝ)*α)
    (hb : travel Finset.univ (u++v) ≤ E₂*α) (hu : Together p u p')
    (hv : Together q v q') :
    travel Finset.univ (p'++q') ≤ smallFee d n K₁ E₃ * α ∧
      travel Finset.univ (m++p'++q') ≤ ((requestCost d K₁ n+smallFee d n K₁ E₃:ℕ):ℝ)*α := by
  have h := bill_travel hu hv
  have ht := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (larger_fee (d := d) (n := n) (K₁ := K₁) he)) ha
  rw [Nat.cast_add,add_mul] at ht
  refine ⟨h.trans ((add_le_add hs hb).trans ht),?_⟩
  rw [List.append_assoc,travel_append,Nat.cast_add,add_mul] at hm ⊢
  linarith only [h,hm,hb,ht]

theorem revised_sections
    (hs : Sections G A T R n K₁ E₁ a b x α cs us es ds f g p q t)
    (ha : 0 ≤ α) (he : E₁+E₂ ≤ E₃)
    (hu : Assigned Visit.letter Letter.generates (cs++us++es) u)
    (hw : Assigned Visit.letter Letter.generates (cs++us++es) w)
    (hp : Preserves t (u++w)) (hz : ∀ v ∈ u++w, ∀ i ∈ R, v i = 0)
    (ht : ∀ i ∈ T, w.sum i = 0) (hb : travel Finset.univ u ≤ E₂*α) :
    ∃ p' q', Sections G A T R n K₁ E₃ a b x α cs us es ds f g p' q' w := by
  obtain ⟨u,v,rfl,hu,hv⟩ := hu.divide
  obtain ⟨p',hu',hp'⟩ := hs.early.add hu
  obtain ⟨q',hv',hq'⟩ := hs.late.add hv
  have hi := Residual.fixed hu'
    (fun _ h => hz _ (List.mem_append_left _ (List.mem_append_left _ h)))
  have hj := Residual.fixed hv'
    (fun _ h => hz _ (List.mem_append_left _ (List.mem_append_right _ h)))
  obtain ⟨hc,hd⟩ := revised_price ha he hs.small hs.cost hb hu' hv'
  refine ⟨p',q',hs.visits,hs.aligned,hs.supply,hs.payment,hp',hq',hw,hs.paid,
    ?_,?_,fun _ h => hz _ (List.mem_append_right _ h),ht,hc,hd,
    hs.account.trans (add_bill hp hu' hv'),hs.regular⟩
  · exact Residual.signs (List.Forall₂.imp (fun _ _ h i hi => (h i hi).symm) (List.Forall₂.flip hi)) hs.signs
  intro k i h
  have h' : p'.sum i = p.sum i := by
    have hh := prefix_fixed hi (p'.length) i h
    rw [List.take_length,hi.length_eq,List.take_length] at hh
    exact hh
  rw [h',prefix_fixed hj k i h]
  exact hs.balance k i h

end VASS.Ordinary.Raw.Terminal.Redemption
