import Statements.Raw
import Proofs.Upper.Return.Short
import Proofs.Upper.Rounding.Floors

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

open Travel

variable {A : End d}

def supply (b t : ℕ) (A : End d) :=
  A.access ++ copies A.gain (t*depthFactor b)

theorem Prepared.walk (h : Prepared G S p b A) (t : ℕ) :
    Walk G p (supply b t A) p := h.access.append (h.gain.copies _)

theorem Prepared.length (h : Prepared G S p b A) (ht : 0 < t) :
    (supply b t A).length ≤ t*endFactor b := by
  rw [supply,List.length_append,copies_length,endFactor,mul_add,← mul_assoc t]
  exact Nat.add_le_add (h.first.trans (Nat.le_mul_of_pos_left _ ht))
    (Nat.mul_le_mul_left _ h.second)

theorem marked_lower (h : Prepared G S x.pc b A) (hv : BoundUpdates G b)
    (ht : 0 < t) (i : Fin d) (hi : t*markFactor b ≤ x.stock i)
    (e : u ++ v = supply b t A) :
    (t*depthFactor b : ℕ) ≤ (x.stock i : ℤ) + effect u i := by
  have hle := h.length ht
  have hu := (h.walk t).subset
  rw [← e,List.length_append] at hle
  rw [← e] at hu
  have hc := (effect_bound (List.append_subset.mp hu).1 i b (fun a ha => hv a ha i)).trans
    (Nat.mul_le_mul_right b (show u.length ≤ t*endFactor b by omega))
  rw [markFactor,mul_add,mul_add,← mul_assoc t (endFactor b) b] at hi
  omega

theorem Prepared.execute (h : Prepared G S x.pc b A) (hv : BoundUpdates G b)
    (ht : 0 < t) (ha : Affordable G S x A) (hm : Marks S x A (t*markFactor b)) :
    ∃ z, Run G x (supply b t A) z ∧ z.pc = x.pc ∧
      ∀ i ∈ S, t*depthFactor b ≤ z.stock i := by
  have hg : Legal A.small (stocks x + effect A.access) A.gain := ha.2.2
  have hf : Legal A.small (stocks x) A.access := fun u v e i hi => ha.2.1 u v e i (h.live hi)
  have hh : Legal A.small (stocks x) (supply b t A) :=
    hf.append (hg.copies (fun i hi => le_trans (by decide) (h.grows _ hi)) _)
  have hl : Legal Finset.univ (stocks x) (supply b t A) := by
    intro u v e i _
    by_cases hi : i ∈ S
    · by_cases he : i ∈ A.small
      · exact hh u v e i he
      · exact le_trans (Int.natCast_nonneg _) (marked_lower h hv ht i (hm i hi he) e.symm)
    · have hw := h.walk t
      rw [e] at hw
      obtain ⟨_,hu,_⟩ := hw.cut
      exact ha.1 i hi _ _ hu
  obtain ⟨z,hz,hp⟩ := Travel.execute (h.walk t) (z := x) rfl hl
  refine ⟨z,hz,hp,fun i hi => Int.ofNat_le.mp ?_⟩
  rw [hz.effect_eq]
  by_cases he : i ∈ A.small
  · rw [supply,effect_append,← add_assoc,effect_copies]
    have hd := ha.2.1.finish i hi
    have hk := mul_le_mul_of_nonneg_left (h.grows i he) (Int.natCast_nonneg (t*depthFactor b))
    rw [mul_one] at hk
    omega
  · exact marked_lower h hv ht i (hm i hi he) (List.append_nil _)

end VASS.Ordinary.Raw
