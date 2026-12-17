import Proofs.Upper.SuffixPayment.Parts

/-! Addition across successive requests. The suffix is used
only once, including any unused part of its original assignment. -/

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

namespace Plain

open Alphabet

variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}
variable {E : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d}

namespace Payment

theorem interchange (p q u v : List (Stock d)) :
    Preserves ((p++q)++(u++v)) ((p++u)++(q++v)) := by
  constructor
  · simp only [List.sum_append]
    ac_rfl
  simp only [expense_append]
  exact le_of_eq (by ac_rfl)

theorem on_tests (h : Payment T cs α p q) (hi : i₀ ∈ T) : q.sum i₀ = p.sum i₀ := by
  obtain ⟨u,hu,he⟩ := h
  have h := congrFun he.1 i₀
  rw [List.sum_append,List.sum_append,Pi.add_apply,Pi.add_apply,PayAt.total hu hi,sum_scaled] at h
  exact add_right_cancel h

theorem unused (hv : Visits G A a b cs) (hα : 0 ≤ α) (he : Preserves p q) :
    Payment T cs α p q := by
  obtain ⟨u,hu,h⟩ := PayAt.original hv T hα
  exact ⟨u,hu,he.append h⟩

theorem append (h : Payment T cs α p q) (h' : Payment T cs β p' q')
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Payment T cs (α+β) (p++p') (q++q') := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,he'⟩ := h'
  obtain ⟨w,hw,ht⟩ := PayAt.together hu hv
  refine ⟨w,ht,?_⟩
  apply ((Preserves.refl _).append (split_allowance hα hβ _)).trans
  exact (interchange ..).trans ((shuffle he he').trans ((Preserves.refl _).append hw.preserves))

theorem widen (h : Payment T cs α p q)
    (hv : Visits G A a b cs) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    Payment T cs 1 p q := by
  simpa using h.append (unused hv (sub_nonneg.mpr hα') (Preserves.refl []))
    hα (sub_nonneg.mpr hα')

theorem finish (h : Payment T cs α p q)
    (hv : Visits G A a b cs) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hp : Ledger.Paid T x (p++moves cs)) (hq : Ledger.Paid T x q) :
    ∃ u, Assigned Visit.letter Letter.generates cs u ∧
      Preserves (p++moves cs) (q++u) ∧ Ledger.Paid T x (q++u) := by
  obtain ⟨u,hu,he⟩ := h.widen hv hα hα'
  refine ⟨_,PayAt.assigned hu,by simpa [scaled] using he,hq.append ?_⟩
  exact (PayAt.paid hu hp.last).mono (fun i hi => by simp [h.on_tests hi])

end Payment

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
