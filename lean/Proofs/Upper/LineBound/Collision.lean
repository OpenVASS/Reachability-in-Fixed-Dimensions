import Statements.FewPeriods
import Proofs.Upper.Periods.Keys

namespace VASS.Ordinary.Raw.Plane

variable {d M N D : ℕ} {s t u a b : Finset (Row d)} {n : Row d → ℕ} {v : Row d}

def combined (s : Finset (Row d)) : Row d := fun i => ∑ v ∈ s, v i

theorem combine_abs (h : ∀ v ∈ s, ∀ i, (v i).natAbs ≤ M) (i : Fin d) :
    (combined s i).natAbs ≤ s.card*M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [combined]
  | @insert v s hv ih =>
    rw [combined,Finset.sum_insert hv,Finset.card_insert_of_notMem hv,
      Nat.succ_mul,Nat.add_comm _ M]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h v (Finset.mem_insert_self ..) i)
      (ih (fun _ he => h _ (Finset.mem_insert_of_mem he))))

theorem count_vectors (h : ∀ v ∈ s, ∀ i, (v i).natAbs ≤ 2^N) :
    s.card ≤ 2^((N+2)*d) := by
  rw [pow_mul]
  apply (row_card h).trans
  apply Nat.pow_le_pow_left
  have : 0 < (2 : ℕ)^N := Nat.pow_pos (by decide)
  rw [pow_add]
  rw [show (2 : ℕ)^2 = 4 by decide]
  omega

theorem collision (h : ∀ v ∈ s, ∀ i, (v i).natAbs ≤ 2^N)
    (hc : supportBound d N < s.card) :
    ∃ a b : Finset (Row d), a ⊆ s ∧ b ⊆ s ∧ (a \ b).Nonempty ∧ combined a = combined b := by
  classical
  let g := s.powerset.image combined
  have hh : ∀ v ∈ g, ∀ i, (v i).natAbs ≤ 2^((N+2)*d + N) := by
    intro v hv i
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    have ht' := Finset.mem_powerset.mp ht
    rw [pow_add]
    exact (combine_abs (s := t) (M := 2^N) (fun w hw => h w (ht' hw)) i).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card ht').trans (count_vectors h)))
  have he : g.card < s.powerset.card := by
    rw [Finset.card_powerset]
    exact lt_of_le_of_lt (count_vectors hh) (Nat.pow_lt_pow_right (by decide) hc)
  obtain ⟨a,ha,b,hb,hn,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := combined) he (fun _ hw => Finset.mem_image_of_mem combined hw)
  have ha' := Finset.mem_powerset.mp ha
  have hb' := Finset.mem_powerset.mp hb
  by_cases h' : a ⊆ b
  · exact ⟨b,a,hb',ha',Finset.sdiff_nonempty.mpr fun e => hn (Finset.Subset.antisymm h' e),he.symm⟩
  exact ⟨a,b,ha',hb',Finset.sdiff_nonempty.mpr h',he⟩

end VASS.Ordinary.Raw.Plane
