import Proofs.Upper.SignedRays.Blend

/-! Select one integral summand with a prescribed nonzero total.
Any test on each position inherited by positive scaling and
conformal splitting passes to the selected summand. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N M E : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

theorem Together.assigned (ht : Together p q r) (hp : Assigned f C cs p)
    (hq : Assigned f C cs q) : Assigned f C cs r := by
  induction ht generalizing cs with
  | nil => exact hp
  | cons _ ih =>
    cases hp with
    | cons h hp =>
      cases hq with
      | cons h' hq => exact .cons (h.add h') (ih hp hq)

theorem SignedBlend.assigned (h : SignedBlend f C B cs p) : Assigned f C cs p := by
  induction h with
  | small hp => exact hp
  | scale ha _ ih => exact ih.scale ha
  | add _ _ ht _ _ ih ih' => exact ht.assigned ih ih'

theorem Together.exact_cons (ht : Together p q r)
    (he : expense ((x+y)::r) = expense (x::p) + expense (y::q)) :
    variation (x+y) = variation x + variation y ∧ expense r = expense p + expense q := by
  simp only [expense_cons] at he
  rw [add_add_add_comm (variation x)] at he
  have ha : variation (x+y) ≤ variation x + variation y :=
    fun i => abs_add_le (x i) (y i)
  constructor
  · exact le_antisymm ha (le_of_add_le_add_right
      (he.ge.trans (add_le_add le_rfl ht.cost)))
  exact le_antisymm ht.cost (le_of_add_le_add_left
    (he.ge.trans (add_le_add ha le_rfl)))

namespace SignedBlend

variable {P : I → Stock d → Prop}

def Passes (f : X → I) (P : I → Stock d → Prop) (cs : List X) (p : List (Stock d)) :=
  List.Forall₂ (fun a v => P (f a) v) cs p

theorem unscale (hs : ∀ i v (α : ℝ), 0 < α → Conic (C i) v → P i (α • v) → P i v)
    (ha : 0 < α) (hp : Assigned f C cs p) (h : Passes f P cs (scaled α p)) :
    Passes f P cs p := by
  induction hp with
  | nil => exact .nil
  | cons h₁ _ ih =>
    cases h with
    | cons h₂ h₃ => exact .cons (hs _ _ _ ha h₁ h₂) (ih h₃)

theorem parts (hs : ∀ i v w, Conic (C i) v → Conic (C i) w →
    variation (v+w) = variation v + variation w → P i (v+w) → P i v ∧ P i w)
    (ht : Together p q r) (hp : Assigned f C cs p) (hq : Assigned f C cs q)
    (he : expense r = expense p + expense q) (h : Passes f P cs r) :
    Passes f P cs p ∧ Passes f P cs q := by
  induction ht generalizing cs with
  | nil => exact ⟨h,h⟩
  | cons ht ih =>
    obtain ⟨ha,he'⟩ := ht.exact_cons he
    cases hp with
    | cons h₁ hp =>
      cases hq with
      | cons h₂ hq =>
        cases h with
        | cons h₃ h =>
          obtain ⟨h₄,h₅⟩ := hs _ _ _ h₁ h₂ ha h₃
          obtain ⟨h₆,h₇⟩ := ih hp hq he' h
          exact ⟨.cons h₄ h₆,.cons h₅ h₇⟩

theorem pick (h : SignedBlend f C B cs p)
    (hs : ∀ i v (α : ℝ), 0 < α → Conic (C i) v → P i (α • v) → P i v)
    (ht : ∀ i v w, Conic (C i) v → Conic (C i) w →
      variation (v+w) = variation v + variation w → P i (v+w) → P i v ∧ P i w)
    (hp : Passes f P cs p) (hr : ∀ j ∈ R, p.sum j = 0) (hd : p.sum i ≠ 0) :
    ∃ q, Assigned f C cs q ∧ Passes f P cs q ∧ (∀ v ∈ q, IntegralChange v) ∧
      (∀ j ∈ R, q.sum j = 0) ∧ 1 ≤ |q.sum i| ∧ travel Finset.univ q ≤ B := by
  induction h with
  | small hm hi hb =>
    exact ⟨_,hm,hp,hi,hr,(IntegralChange.total hi).gap hd,hb⟩
  | @scale p α ha h ih =>
    simp only [sum_scaled,Pi.smul_apply,smul_eq_mul] at hd hr
    have ha' := (mul_ne_zero_iff.mp hd).1
    exact ih (unscale hs (lt_of_le_of_ne ha (Ne.symm ha')) h.assigned hp)
      (fun j hj => (mul_eq_zero.mp (hr j hj)).resolve_left ha') (mul_ne_zero_iff.mp hd).2
  | @add p q r h g hw he hv ih ig =>
    obtain ⟨hp,hq⟩ := parts ht hw h.assigned g.assigned he hp
    have h₁ (j) (hj : j ∈ R) : p.sum j = 0 ∧ q.sum j = 0 := by
      have h₂ := congrFun hv j
      simp only [variation,hr j hj,abs_zero,Pi.add_apply] at h₂
      exact ⟨abs_eq_zero.mp (by linarith only [h₂,abs_nonneg (p.sum j),abs_nonneg (q.sum j)]),
        abs_eq_zero.mp (by linarith only [h₂,abs_nonneg (p.sum j),abs_nonneg (q.sum j)])⟩
    by_cases hi : p.sum i = 0
    · rw [hw.total,Pi.add_apply,hi,zero_add] at hd
      exact ig hq (fun j hj => (h₁ j hj).2) hd
    exact ih hp (fun j hj => (h₁ j hj).1) hi

end SignedBlend
end VASS.Linear.Ledger
