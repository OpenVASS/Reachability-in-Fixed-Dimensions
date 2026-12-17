import Statements.Minima
import Proofs.Upper.Abundance.Theorem

namespace VASS.Ordinary.Raw.Minimum

open GuardMap
variable {d p q r k b L M N B R a t : ℕ} {G H W w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d} {g : Fin d → Fin d} {h : Fin d → ℕ}
    {C : Fin k → List (Arc d)}

def peak (C : Fin k → List (Arc d)) (i : Fin d) :=
  Finset.univ.sup fun z => (effect (C z) i).natAbs

def height (C : Fin k → List (Arc d)) (i : Fin d) := max 1 (peak C i)

def weights (C : Fin k → List (Arc d)) (i : Fin d) :=
  ∏ j ∈ Finset.univ.erase i, height C j

def maximum (C : Fin k → List (Arc d)) := ∏ j, height C j

theorem scale_peak (C : Fin k → List (Arc d)) (i : Fin d) :
    weights C i * height C i = maximum C :=
  Finset.prod_erase_mul _ _ (Finset.mem_univ _)

theorem weight_pos (C : Fin k → List (Arc d)) (i : Fin d) : 0 < weights C i :=
  Finset.prod_pos fun _ _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

theorem max_pos (C : Fin k → List (Arc d)) : 0 < maximum C :=
  Finset.prod_pos fun _ _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

theorem weight_bound (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hc : Catalogue G C) (i : Fin d) : weights C i ≤ (L*L+1)^L := by
  have h (i : Fin d) : height C i ≤ L*L+1 := by
    apply max_le (by omega)
    apply Finset.sup_le
    intro j _
    obtain ⟨_,hw⟩ := (hc.simple j).1
    exact (effect_bound hw.subset i L (fun _ h => hv _ h _)).trans
      ((Nat.mul_le_mul_right _ ((hc.simple j).length_le.trans hl)).trans (Nat.le_succ _))
  have hm : maximum C ≤ ∏ _ : Fin d, (L*L+1) :=
    Finset.prod_le_prod' fun i _ => h i
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hm
  have hl' : 0 < height C i := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  exact (Nat.le_mul_of_pos_right _ hl').trans ((scale_peak C i).le.trans
    (hm.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hd)))

theorem limit (C : Fin k → List (Arc d)) (i : Fin d) (z : Fin k) :
    ((weights C i : ℤ) * effect (C z) i).natAbs ≤ maximum C := by
  rw [Int.natAbs_mul,Int.natAbs_natCast,← scale_peak C i]
  exact Nat.mul_le_mul_left _ ((Finset.le_sup (f := fun t => (effect (C t) i).natAbs)
    (Finset.mem_univ z)).trans (le_max_right ..))

theorem hit {a' : Fin k} (he : effect (C a') i ≠ 0) :
    ∃ z, ((weights C i : ℤ) * effect (C z) i).natAbs = maximum C := by
  have h : 0 < (effect (C a') i).natAbs := by omega
  have hl : 0 < peak C i := h.trans_le (Finset.le_sup (f := fun t =>
    (effect (C t) i).natAbs) (Finset.mem_univ _))
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨_,Finset.mem_univ a'⟩
    (fun t => (effect (C t) i).natAbs)
  refine ⟨z,?_⟩
  rw [Int.natAbs_mul,Int.natAbs_natCast,← scale_peak C i,height,max_eq_right hl,peak,hz]

end VASS.Ordinary.Raw.Minimum
