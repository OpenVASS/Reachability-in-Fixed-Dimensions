import Statements.Carrier
import Proofs.Upper.Mixed.Repeat
import Proofs.Upper.Axes.Insert

namespace VASS.Ordinary.Raw.Carrier

open Rounding
variable {d k p q M N B a b L : ℕ} {G T W w u v c : List (Arc d)}
    {i j : Fin d} {I : Type} [Fintype I] {C : I → List (Arc d)} {n : I → ℕ}
    {f : Bool}

def Good (f : Bool) (x : ℤ) := if f then 0 ≤ x else x ≤ 0

def Safe (f : Bool) (i : Fin d) (w : List (Arc d)) (B : ℕ) :=
  ∀ u v, w = u ++ v → if f then -(B : ℤ) ≤ effect u i else effect v i ≤ B

theorem safe_short (hw : w ⊆ G) (hv : BoundUpdates G k) :
    Safe f i w (w.length*k) := by
  rintro u v rfl
  have h₁ := effect_bound (List.append_subset.mp hw).1 i k (fun _ h => hv _ h _)
  have h₂ := effect_bound (List.append_subset.mp hw).2 i k (fun _ h => hv _ h _)
  rw [List.length_append,add_mul]
  split <;> omega

theorem safe_copies (hc : c ⊆ G) (hv : BoundUpdates G k)
    (he : Good f (effect c i)) (a : ℕ) :
    Safe f i (copies c a) (c.length*k) ∧ Good f (effect (copies c a) i) := by
  have h : Good f (effect (copies c a) i) := by
    rw [effect_copies]
    cases f
    · exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) he
    · exact mul_nonneg (Int.natCast_nonneg _) he
  refine ⟨?_,h⟩
  intro u v e
  have hl := (Exchange.copies_range hc le_rfl hv e i).1
  cases f
  · change effect v i ≤ _
    change effect (copies c a) i ≤ 0 at h
    rw [e,effect_append] at hl h
    omega
  · change -(c.length*k : ℕ) ≤ effect u i
    change 0 ≤ effect (copies c a) i at h
    omega

theorem Safe.splice (h : Safe f i (u ++ v) M) (hc : Safe f i c N)
    (he : Good f (effect c i)) : Safe f i (u ++ (c ++ v)) (M+N) := by
  intro r s e
  rcases List.append_eq_append_iff.mp e with ⟨a,rfl,h₁⟩|⟨a,rfl,rfl⟩
  · rcases List.append_eq_append_iff.mp h₁ with ⟨b,rfl,rfl⟩|⟨b,rfl,rfl⟩
    · have hh := h (u ++ b) _ (List.append_assoc ..).symm
      cases f <;> simp only [Good,Bool.false_eq_true,if_false,if_true,effect_append] at he hh ⊢ <;>
        omega
    · have hh := h u v rfl
      have hg := hc a b rfl
      cases f <;> simp only [Bool.false_eq_true,if_false,if_true,effect_append] at hh hg ⊢ <;>
        omega
  · have hh := h r _ (List.append_assoc ..)
    cases f <;> simp only [Good,Bool.false_eq_true,if_false,if_true,effect_append] at he hh ⊢ <;>
      omega

end VASS.Ordinary.Raw.Carrier
