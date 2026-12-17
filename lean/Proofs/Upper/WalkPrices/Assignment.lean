import Proofs.Upper.WalkPrices.Error

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Ordered.Family

variable {I X J T : Type} {U : I → Type} {d M D R : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} [Fintype X]
    {z : (i : I) → Fin (s i+1) → Stock d}
    {W : (i : I) → Fin (s i) → Journey d} {L V E : I → ℕ}

noncomputable def fractions (m : (i : I) → Fin (s i) → Fin (c i) → ℕ) (D : ℕ)
    (i : I) (k : Fin (s i)) (a : Fin (c i)) : ℝ := (m i k a : ℝ)/D

theorem Inventory.inventories (h : Inventory F w z W D R L V E) :
    ∃ m : (i : I) → Fin (s i) → Fin (c i) → ℕ, ∀ i k,
      Erased (W i k).graph (W i k).word ((F.part i).gain (fractions m D i) k) := by
  have hv (i : I) (k : Fin (s i)) :=
    old_counts _ _ _ _ _ _ (h.old i k).run.walk h.positive (h.old i k).cover
  exact ⟨fun i k => (hv i k).choose,fun i k => (hv i k).choose_spec⟩

theorem Inventory.lower (h : Inventory F w z W D R L V E)
    (i : I) (k : Fin (s i+1)) (j : Fin d) : -(E i : ℝ) ≤ z i k j := by
  cases k using Fin.cases with
  | zero =>
    let l : Fin (s i) := ⟨0,h.visits i⟩
    have he : l.castSucc = 0 := Fin.ext rfl
    rw [← he];exact (h.old i l).start_low j
  | succ k => exact (h.old i k).finish_low j

theorem error_lower (L V E : ℕ) : -(error L V E : ℝ) ≤ -(E : ℝ) :=
  neg_le_neg (Nat.cast_le.mpr (Nat.le_add_left _ _))

theorem Inventory.nominal (h : Inventory F w z W D R L V E)
    (m : (i : I) → Fin (s i) → Fin (c i) → ℕ)
    (hm : ∀ i k, Erased (W i k).graph (W i k).word ((F.part i).gain (fractions m D i) k)) :
    F.Nominal w (fractions m D) z (R : ℝ)
      (fun i => (error (L i) (V i) (E i) : ℝ)) :=
  { nonneg := Nat.cast_nonneg _
    inputs := h.inputs
    equations := h.equations
    marks := h.marks
    errors := fun _ => Nat.cast_nonneg _
    sides := fun i t => (error_lower _ _ _).trans (h.sides i t)
    counts := fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    start := h.start
    finish := h.finish
    lower := fun i k j => (error_lower _ _ _).trans (h.lower i k j)
    internal := h.internal
    balances := fun i k j => (h.old i k).balance (hm i k) j }

end VASS.Ordinary.Journey
