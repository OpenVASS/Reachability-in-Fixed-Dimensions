import Proofs.Upper.ParallelPool.Books

/-! Keep a second list of projected payments for the stock
calculation. It places exactly one change at the marked position.
The actual list has an admitted movement at each visit. -/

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

namespace Parallel

def zeros (cs : List (Visit d P)) := cs.map (fun _ => (0:Stock d))

def mark (us es : List (Visit d P)) (x : Stock d) := zeros us ++ x::zeros es

def Reads (T : Finset (Fin d)) (σ β : ℝ) (cs : List (Visit d P))
    (p q : List (Stock d)) :=
  ∀ k, ∀ i ∈ T, (p.take k).sum i =
    σ*((pooled cs).take k).sum i + β*(q.take k).sum i

theorem mark_length (us es : List (Visit d P)) (x : Stock d) (E : Visit d P) :
    (mark us es x).length = (us++E::es).length := by
  simp [mark,zeros]

theorem mark_account (us es : List (Visit d P)) (x : Stock d) :
    Preserves [x] (mark us es x) := by
  refine ⟨by simp [mark,zeros],?_⟩
  simp only [mark,zeros,expense_append,expense_cons,expense_zero,expense_nil,zero_add,add_zero,le_refl]

theorem take_zero (cs : List (Visit d P)) (k) : ((zeros cs).take k).sum = 0 := by
  simp [zeros]

theorem reads_mark (hy : ∀ i ∈ T, y i = σ*E.moves.sum i + β*x i) :
    Reads T σ β (E::es++vs) (y::scaled σ (pooled (es++vs))) (mark [] es x) := by
  intro k i hi
  cases k with
  | zero => simp
  | succ k =>
    change ((y :: scaled σ (pooled (es++vs))).take (k+1)).sum i =
      σ*((E.moves.sum :: pooled (es++vs)).take (k+1)).sum i +
        β*((x::zeros es).take (k+1)).sum i
    simp only [List.take_succ_cons,List.sum_cons,take_zero,take_scaled,sum_scaled,
      Pi.smul_apply,Pi.add_apply,Pi.zero_apply,smul_eq_mul,hy i hi]
    ring

theorem Reads.lead (h : Reads T σ β cs p q) (F : Visit d P) :
    Reads T σ β (F::cs) ((scaled σ F.moves).sum::p) (0::q) := by
  intro k i hi
  cases k with
  | zero => simp
  | succ k =>
    change (((scaled σ F.moves).sum::p).take (k+1)).sum i =
      σ*((F.moves.sum::pooled cs).take (k+1)).sum i + β*((0::q).take (k+1)).sum i
    simp only [List.take_succ_cons,List.sum_cons,Pi.add_apply,Pi.zero_apply,h k i hi,
      sum_scaled,Pi.smul_apply,smul_eq_mul]
    ring

theorem recorded (hu : Visits G A b j us) (he : Visits G A j k (E::es))
    (hv : Visits G A k l vs) (hσ : 1/2 ≤ σ) (hh : E.letter.admits x)
    (hs : Z.Settles V T (scaled (1/2) E.moves ++ scaled β t) [x]) :
    ∃ u, Assigned Visit.letter Letter.generates (us++(E::es)++vs) u ∧
      Z.Settles V T (scaled σ (moves (us++(E::es)++vs)) ++ scaled β t) u ∧
      Reads T σ β (us++(E::es)++vs) u (mark us es t.sum) := by
  have h₀ : 0 ≤ σ := by linarith
  induction hu with
  | nil =>
    obtain ⟨y,hy,hy',hread⟩ := half_remainder hσ hh (he.mem List.mem_cons_self).2.2 hs
    have hrest : Visits G A (E.last+1) l (es++vs) := by
      cases he with
      | cons _ h => exact h.append hv
    have hpay := scaled_preserves hrest.coarsens.1.preserves h₀
    have h₁ := hy'.right hpay
    refine ⟨_,.cons hy (Assigned.scale (f := Visit.letter) (C := Letter.generates) hrest.coarsens.2 h₀),?_,reads_mark hread⟩
    apply h₁.transfer
    change Preserves (scaled σ (E.moves++moves (es++vs)) ++ scaled β t) _
    rw [append_scaled,List.append_assoc,List.append_assoc]
    exact (Preserves.refl _).append (commute ..)
  | @cons F b cs hf _ ih =>
    obtain ⟨u,ha,hb,hr⟩ := ih he
    refine ⟨_,.cons (one_offer hf.admits h₀) ha,?_,hr.lead F⟩
    have h₁ := hb.left (Preserves.single (scaled σ F.moves))
    simp only [List.cons_append,moves_cons,append_scaled,List.append_assoc] at h₁ ⊢
    exact h₁

end Parallel
end VASS.Ordinary.Raw.Terminal.Redemption
