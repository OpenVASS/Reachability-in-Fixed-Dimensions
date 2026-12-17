import Proofs.Upper.ParallelPool.Mark

/-! The very first movement receives the outstanding correction.
From this position on the correction cancels from every tested
prefix balance. No stock is tested between simultaneous changes. -/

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

def ReadTail (T : Finset (Fin d)) (F : Visit d P) (cs : List (Visit d P))
    (σ δ β : ℝ) (y : Stock d) (p q : List (Stock d)) :=
  ∀ k, 0 < k → ∀ i ∈ T, (p.take k).sum i =
    σ*((pooled (F::cs)).take k).sum i + β*(q.take k).sum i + y i - δ*F.moves.sum i

noncomputable def remaining (F : Visit d P) (cs : List (Visit d P)) (σ δ : ℝ) (y : Stock d) :=
  scaled (σ-δ) F.moves ++ [y] ++ scaled σ (moves cs)

theorem Reads.first (h : Reads T σ β cs p q) (F : Visit d P) (δ : ℝ) (y : Stock d) :
    ReadTail T F cs σ δ β y (((scaled (σ-δ) F.moves).sum+y)::p) (0::q) := by
  rintro (_|k) hk i hi
  · contradiction
  change ((((scaled (σ-δ) F.moves).sum+y)::p).take (k+1)).sum i =
    σ*((F.moves.sum::pooled cs).take (k+1)).sum i +
      β*((0::q).take (k+1)).sum i + y i - δ*F.moves.sum i
  simp only [List.take_succ_cons,List.sum_cons,Pi.add_apply,Pi.zero_apply,h k i hi,
    sum_scaled,Pi.smul_apply,smul_eq_mul]
  ring

theorem with_correction (hu : Visits G A b j (F::us)) (he : Visits G A j k (E::es))
    (hv : Visits G A k l vs) (hσ : 1/2 ≤ σ) (hh : E.letter.admits x)
    (hs : Z.Settles V T (scaled (1/2) E.moves ++ scaled β t) [x])
    (hδ : δ ≤ σ) (hy : F.letter.admits y) :
    ∃ u, Assigned Visit.letter Letter.generates (F::(us++(E::es)++vs)) u ∧
      Z.Settles V T (remaining F (us++(E::es)++vs) σ δ y ++ scaled β t) u ∧
      ReadTail T F (us++(E::es)++vs) σ δ β y u (mark (F::us) es t.sum) := by
  cases hu with
  | cons hF hu =>
    obtain ⟨u,ha,hb,hr⟩ := recorded hu he hv hσ hh hs
    have hf := one_offer hF.admits (sub_nonneg.mpr hδ)
    refine ⟨_,.cons (hf.add hy) ha,?_,hr.first F δ y⟩
    have h := hb.left (Preserves.single (scaled (σ-δ) F.moves ++ [y]))
    rw [List.sum_append,List.sum_singleton] at h
    rw [remaining,List.append_assoc (scaled _ _ ++ [_])]
    exact h

theorem together_of_length (h : p.length = q.length) : ∃ t, Together p q t := by
  induction p generalizing q with
  | nil =>
    obtain rfl : q = [] := List.length_eq_zero_iff.mp h.symm
    exact ⟨[],.nil⟩
  | cons v p ih =>
    cases q with
    | nil => simp at h
    | cons w q =>
      obtain ⟨t,ht⟩ := ih (by simpa using h)
      exact ⟨_,.cons ht⟩

theorem adjusted_stock
    (h : PaidBlock G A T R D a b x cs us (E::es) vs fs m t w) :
    ∃ z, Together m (mark us es w.sum) z ∧ Ledger.Paid T x (moves fs++z++t) := by
  obtain ⟨z,hz⟩ := together_of_length (h.first.length_eq.symm.trans
    (mark_length us es w.sum E).symm)
  exact ⟨_,hz,(h.adjust _ _ (mark_account us es _) hz).1⟩

end Parallel
end VASS.Ordinary.Raw.Terminal.Redemption
