import Statements.UniformGain
import Proofs.Upper.SparseGain.List
import Proofs.Upper.Accounting.Gap

namespace VASS.Ordinary.Travel
open Linear

variable {d p q L V M E k N B : ℕ} {G w u v b : List (Arc d)} {S C U : Finset (Fin d)}
    {a : Loop d} {l : List (Loop d)}

theorem count_mono {m n : ℕ} (h : m ≤ n) (M : ℕ) : gainCount m M ≤ gainCount n M := by
  apply Nat.mul_le_mul h
  unfold minorSize
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) h)

theorem fewer {α : Type} [DecidableEq α] {f : α → Row d} {u : List α} (h : positiveSum f U u) :
    ∃ v : List α, v ⊆ u ∧ positiveSum f U v ∧ v.toFinset.card ≤ d := by
  let M := u.toFinset.sup fun a => U.sup fun i => (f a i).natAbs
  obtain ⟨v,hv,hp,hc,_⟩ := sparse_list f U u M h (fun a ha i hi =>
    Finset.le_sup_of_le (List.mem_toFinset.mpr ha) (Finset.le_sup (f := fun i => (f a i).natAbs) hi))
  exact ⟨v,hv,hp,hc.trans (by simpa using Finset.card_le_univ U)⟩

theorem levels_mono (d L V : ℕ) : Monotone (levels d L V) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [levels];omega

theorem threshold (hc : l.toFinset.card ≤ d) (L V : ℕ) :
    ∃ M, localSize d L V M ≤ gainSize d L V ∧ ∀ a ∈ l, ∀ i,
      a.entry i ≤ M ∨ (cutoff d L V M (accuracy d L V M) : ℤ) ≤ a.entry i := by
  let I := ↥l.toFinset × Fin d
  let f (j : I) := (j.1.val.entry j.2).toNat
  have hb : Fintype.card I ≤ d*d := by
    unfold I
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hc
  obtain ⟨n,hn,hg⟩ := Scan.gap (levels_mono d L V) [f] 0 1
  refine ⟨levels d L V n,Finset.le_sup (f := fun k => localSize d L V (levels d L V k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hn.trans hb))),?_⟩
  intro a ha i
  have h := hg (⟨a,List.mem_toFinset.mpr ha⟩,i)
  simp only [List.mem_singleton,forall_eq,exists_eq_left,Nat.mul_one,Nat.zero_add,f] at h
  have he : levels d L V (n+1) = levels d L V n + cutoff d L V (levels d L V n)
      (accuracy d L V (levels d L V n)) + 1 := rfl
  omega

end VASS.Ordinary.Travel
