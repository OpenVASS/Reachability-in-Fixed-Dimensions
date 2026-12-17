import Statements.Room
import Proofs.Upper.Preparation.Theorem

namespace VASS.Ordinary.Raw.Reward.Space

open Rounding Journey Travel
variable {d m L M N B D E F K T X H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {S U : Finset (Fin d)} {σ : ℤ}
    {C : Fin m → List (Arc d)} {n : Fin m → ℕ}

def amount (L T : ℕ) := T+L*L+1

def height (L T : ℕ) := amount L T + amount L T*(L*L)

theorem increase (he : (y.stock i : ℤ) = x.stock i + effect W i + effect u i)
    (hm : (effect W i).natAbs ≤ L*L) (hx : x.stock i ≤ T)
    (hy : i ≠ j → height L T ≤ max (x.stock i) (y.stock i))
    (hi : 1 ≤ effect c j) (hc : (effect c i).natAbs ≤ L*L) :
    0 < effect (u ++ copies c (amount L T)) i := by
  rw [effect_append,effect_copies]
  have h₀ : (amount L T : ℤ) = (T : ℤ) + ((L*L : ℕ) : ℤ) + 1 := by
    simp [amount]
  by_cases h : i = j
  · subst i
    have := mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg (amount L T))
    rw [mul_one] at this
    omega
  · have := hy h
    unfold height at this
    have hb : ((amount L T : ℤ) * effect c i).natAbs ≤ amount L T * (L*L) := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ hc
    omega

theorem connected (hg : Linked G p) (hw : Walk G q w q) (hn : w ≠ []) :
    Restores ∅ w ∧ ∃ r, SameComponent G p r ∧ Walk G r w r := by
  refine ⟨by simp [Restores],q,?_,hw⟩
  cases hw with
  | nil => contradiction
  | cons ha => exact hg _ ha

theorem source (hw : Run G x w y) (hg : Linked G x.pc)
    (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hc : Walk G q c q) (hc' : c.length ≤ L) (hi : 1 ≤ effect c j)
    (hx : ∀ i ∈ U, x.stock i ≤ T)
    (hy : ∀ i ∈ U, i ≠ j → height L T ≤ max (x.stock i) (y.stock i)) :
    ∃ cs, Supply G x.pc ∅ U cs := by
  obtain ⟨W,cs,hW,he,hs,hp⟩ := cycle_erasure _ _ _ _ hw.walk
  have hW' := (hW.length_le he.of_append_left).trans hl
  refine ⟨cs ++ List.replicate (amount L T) c,fun u hu => ?_,fun i h => ?_⟩
  · rcases List.mem_append.mp hu with hu|hu
    · obtain ⟨⟨r,hr⟩,hn,_⟩ := hs u hu
      exact connected hg hr hn
    · obtain rfl := (List.mem_replicate.mp hu).2
      exact connected hg hc (by rintro rfl;simp at hi)
  · rw [List.flatten_append]
    change 0 < effect (cs.flatten ++ copies c (amount L T)) i
    apply increase (W := W) _ _ (hx i h) (hy i h) hi
    · exact (effect_bound hc.subset i L (fun _ e => hv _ e i)).trans
        (Nat.mul_le_mul_right _ hc')
    · rw [hw.effect_eq,effect_perm hp,effect_append,add_assoc]
    · exact (effect_bound hW.subset i L (fun _ e => hv _ e i)).trans
        (Nat.mul_le_mul_right _ hW')

end VASS.Ordinary.Raw.Reward.Space
