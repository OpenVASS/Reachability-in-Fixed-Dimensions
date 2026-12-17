import Proofs.Upper.LineStock.Split

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

variable {d n k B : ℕ} {H : Space d} {J : Finset (Fin d)}
  {α : Stock d} {m : Fin n → Stock d} {a b f : Fin n → ℝ} {x y t : ℝ}

namespace Matching

variable {i j : Fin n} {z u : ℝ × (Fin n → ℝ)} {S T : Finset (Fin n)}

def ledger (m : Fin n → Stock d) :
    (ℝ × (Fin n → ℝ)) →ₗ[ℝ] (ℝ × Stock d × Stock d) where
  toFun := fun z => (z.1,∑ i, z.2 i • m i,∑ i, z.2 i • variation (m i))
  map_add' := by
    intro x y
    simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro x y
    simp [Finset.smul_sum,smul_smul]

def balance (f : Fin n → ℝ) (k : ℕ) : (ℝ × (Fin n → ℝ)) →ₗ[ℝ] ℝ where
  toFun := fun z => amount f z k
  map_add' := by
    intro x y
    simp only [amount,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,ite_add_zero,
      Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro x y
    simp [amount,mul_add,Finset.mul_sum,mul_ite,mul_assoc]

variable {I : Type} {s : Finset I} {v : I → ℝ × (Fin n → ℝ)} {r : I → ℝ}

theorem mix (hv : ∀ i ∈ s, Pair f (v i)) (hr : ∀ i ∈ s, 0 ≤ r i) :
    Solvent f (∑ i ∈ s, r i • v i) ∧ Times (s.card * 2) (∑ i ∈ s, r i • v i).2 := by
  constructor
  · constructor
    · rw [Prod.fst_sum]
      exact sum_nonneg fun i hi => mul_nonneg (hr i hi) (hv i hi).1.cash
    · intro k
      rw [Prod.snd_sum,Finset.sum_apply]
      exact sum_nonneg fun i hi => mul_nonneg (hr i hi) ((hv i hi).1.weights _)
    · intro k
      change 0 ≤ balance f k (∑ i ∈ s, r i • v i)
      rw [map_sum]
      apply sum_nonneg
      intro i hi
      rw [map_smul]
      exact mul_nonneg (hr i hi) ((hv i hi).1.floor k)
  classical
  choose! T ht hg using fun i hi => (hv i hi).2
  refine ⟨s.biUnion T,?_,?_⟩
  · exact card_biUnion_le.trans ((Finset.sum_le_sum ht).trans (by simp))
  intro j hj
  rw [Prod.snd_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have he := hg i hi j (fun h => hj (mem_biUnion.mpr ⟨i,hi,h⟩))
  simp [he]

theorem save (hz : Solvent f z) (m : Fin n → Stock d) :
    ∃ u, Solvent f u ∧ Times (4*d+2) u.2 ∧ ledger m u = ledger m z := by
  obtain ⟨I,fi,v,r,hv,hr,he⟩ := split_all hz
  obtain ⟨s,b,_,hs,hb,ha⟩ :=
    Conic.sparse univ (fun i => ledger m (v i)) r (fun i _ => hr i)
  obtain ⟨ht,hc⟩ := mix (fun i _ => hv i) hb
  refine ⟨_,ht,?_,?_⟩
  · have hcard : s.card ≤ 1 + (d+d) := by
      simpa [Stock,Module.finrank_prod,Module.finrank_pi] using hs
    obtain ⟨T,hT,h₀⟩ := hc
    exact ⟨T,by omega,h₀⟩
  · rw [← he,map_sum,map_sum]
    simpa only [map_smul] using ha

end Matching
end VASS.Ordinary.Raw.Terminal
