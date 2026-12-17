import Proofs.Upper.Family.Attach

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

variable [Fintype I] [Fintype J] [Fintype T] [∀ k, Fintype (U k)]

def volume (F : Family I X J T U d s c) (k : I) :=
  Fintype.card (Bodies d s c k) + Fintype.card (Equations Empty d (s k)) +
  Fintype.card (Outputs (U k) (F.part k).active (s k) (c k))

theorem exterior_size (F : Family I X J T U d s c) :
    Fintype.card X + Fintype.card J + Fintype.card T ≤ F.extent :=
  Nat.le_add_right _ _

theorem subtotal {a b : I → ℕ} (h : ∀ j, a j ≤ b j) (S : Finset I) :
    (∑ j : ↥S, a j.val) ≤ ∑ j, b j := by
  rw [← Finset.sum_subtype S (fun k => Iff.rfl) a]
  exact (Finset.sum_le_sum (fun k _ => h k)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))

omit [Fintype X] [Fintype J] [Fintype T] in
theorem volume_le (F : Family I X J T U d s c) (i : I) :
    F.volume i ≤ ∑ j, F.volume j :=
  Finset.single_le_sum (f := F.volume) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem sizes (F : Family I X J T U d s c) (S : Finset I) (i : I) :
    Fintype.card (Inputs (Base X d s c) d (s i) (c i)) ≤ 2*F.extent ∧
    Fintype.card (Equations (Rows J d s S) d (s i)) ≤ 2*F.extent ∧
    Fintype.card (Outputs (TestsAt F S i) (F.part i).active (s i) (c i)) ≤ 2*F.extent := by
  have h₁ : (∑ k, Fintype.card (Bodies d s c k)) ≤ ∑ k, F.volume k :=
    Finset.sum_le_sum fun k _ => by unfold volume;omega
  have h₂ := subtotal (b := F.volume) (a := fun k => Fintype.card (Equations Empty d (s k)))
    (fun k => by dsimp only [volume];omega) S
  have h₃ := subtotal (b := F.volume)
    (a := fun k => Fintype.card (Outputs (U k) (F.part k).active (s k) (c k)))
    (fun k => by dsimp only [volume];omega) S
  have hv := F.volume_le i
  have he : F.extent =
      Fintype.card X + Fintype.card J + Fintype.card T + ∑ k, F.volume k := rfl
  rw [he]
  conv at hv => lhs;unfold volume
  simp only [Inputs,Base,Combined,Bodies,Private,Equations,Outputs,Rows,TestsAt,
    Fintype.card_sum,Fintype.card_sigma] at h₁ h₂ h₃ hv ⊢
  omega

end VASS.Linear.Ordered.Family
