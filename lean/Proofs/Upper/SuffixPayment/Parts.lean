import Statements.SuffixPayment
import Proofs.Upper.PlainSelection.Theorem

/-! Pointwise superposition at the reserved visits. It may
decrease physical variation further by cancellation. -/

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

namespace PayAt

theorem together (hu : List.Forall₂ (PayAt T α) cs u)
    (hv : List.Forall₂ (PayAt T β) cs v) :
    ∃ w, Together u v w ∧ List.Forall₂ (PayAt T (α+β)) cs w := by
  induction hu generalizing v with
  | nil => cases hv;exact ⟨[],.nil,.nil⟩
  | cons hx _ ih =>
    cases hv with
    | cons hy hl =>
      obtain ⟨w,hw,hm⟩ := ih hl
      refine ⟨_,.cons hw,.cons ⟨Conic.add hx.1 hy.1,?_⟩ hm⟩
      intro i hi
      rw [Pi.add_apply,hx.2 i hi,hy.2 i hi,add_mul]

theorem assigned (h : List.Forall₂ (PayAt T α) cs u) :
    Assigned Visit.letter Letter.generates cs u := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.1 ih

theorem total (h : List.Forall₂ (PayAt T α) cs u) (hi : i₀ ∈ T) :
    u.sum i₀ = α * (moves cs).sum i₀ := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [List.sum_cons,moves_cons,List.sum_append,Pi.add_apply,Pi.add_apply,h.2 _ hi,ih,mul_add]

theorem paid (h : List.Forall₂ (PayAt T 1) cs u) (hp : Ledger.Paid T x (moves cs)) :
    Ledger.Paid T x u := by
  induction h generalizing x with
  | nil => exact hp
  | @cons F y cs u h _ ih =>
    rw [moves_cons] at hp
    have he (i) (hi : i ∈ T) : (x+y) i = (x+F.moves.sum) i := by
      simp [h.2 _ hi]
    have h₁ := Paid.single (v := y) (fun _ hi => hp.start hi)
      (fun i hi => (he i hi).symm ▸ hp.first.finish hi)
    have h₂ := (ih hp.last).mono (y := x+y) (fun _ hi => (he _ hi).ge)
    simpa using h₁.append (by simpa using h₂ : Ledger.Paid T (x+[y].sum) u)

theorem original (hv : Visits G A a b cs) (T : Finset (Fin d)) (hα : 0 ≤ α) :
    ∃ u, List.Forall₂ (PayAt T α) cs u ∧ Preserves (scaled α (moves cs)) u := by
  induction hv with
  | nil => exact ⟨[],.nil,.refl _⟩
  | @cons F b cs hf _ ih =>
    obtain ⟨u,hu,he⟩ := ih
    have ht : PayAt T α F (scaled α F.moves).sum := by
      rw [sum_scaled]
      exact ⟨hf.admits.scale hα,fun _ _ => rfl⟩
    refine ⟨_,.cons ht hu,?_⟩
    rw [moves_cons,scaled,List.map_append]
    exact (Preserves.single (scaled α F.moves)).append he

end PayAt

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
