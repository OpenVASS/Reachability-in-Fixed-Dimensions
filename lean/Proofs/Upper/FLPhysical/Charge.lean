import Proofs.Upper.FLPhysical.Base

/-! Charge both the used words and the jumps on physical stock sites. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords

open Matrix Travel VASS.Linear.Ordered VASS.Linear VASS.Linear.Ledger VASS.Linear.Timeline Retain Finset

variable {d n P D : ℕ} {T : Finset (Fin d)} {S : Positions d n P}
    {x : Stock d} {z : T → ℝ} {m : Fin (n+1) → T → ℝ}
    {a : Fee d P → ℝ} {Γ : ℝ} {K : Type} [Fintype K] (w : OriginalWords S D T K)

theorem physicalStock_step (x : Stock d) (t : Fin n) {i : Fin d} (hi : i ∈ T) :
    physicalStock S x (t.val+1) i - physicalStock S x t i =
      ∑ k, if w.time k = t then w.weight k * liftRow (effect (w.word k)) i else 0 := by
  have ht : t.val < (List.ofFn S.old).length := by simp
  unfold physicalStock
  rw [List.take_succ_eq_append_getElem ht,List.sum_append,List.sum_singleton,
    List.getElem_ofFn,← add_assoc,Pi.add_apply,add_sub_cancel_left]
  exact w.represents.change t ⟨i,hi⟩

variable (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old))
    (h : Prices (S.job T x (x+(List.ofFn S.old).sum)) w.steps w.weight z m a Γ)

include hp h

theorem physical_charge (J : Finset (Fin (n+1))) (hJ : ∀ k ∈ J, k.val < n) :
    (∑ k, w.weight k * physicalPairing S T (physicalPrice T z m) a (w.time k) (w.word k)) +
      (∑ k ∈ J, ∑ i : T, m k i * physicalStock S x k i) ≤ Γ := by
  obtain ⟨hplan,he⟩ := w.plan hp
  refine le_trans (le_of_eq ?_) (h.internal_charge hplan he J hJ)
  congr 1
  · simp only [physicalPairing_eq,steps]
  apply sum_congr rfl
  intro k _
  exact sum_congr rfl fun i _ => congrArg (m k i * ·)
    (w.represents.at_cut x (x+(List.ofFn S.old).sum) S k i)

theorem physical_pairing_charge :
    (∀ k, 0 ≤ physicalPairing S T (physicalPrice T z m) a (w.time k) (w.word k)) ∧
    (∑ k, w.weight k * physicalPairing S T (physicalPrice T z m) a (w.time k) (w.word k)) ≤ Γ := by
  constructor
  · intro k
    rw [physicalPairing_eq]
    exact h.options k
  simpa using w.physical_charge hp h ∅ (by simp)

theorem physical_cut_charge (J : Finset (Fin (n+1))) (hJ : ∀ k ∈ J, k.val < n) :
    (∑ k ∈ J, ∑ i : T, m k i * physicalStock S x k i) ≤ Γ := by
  exact le_trans (le_add_of_nonneg_left (sum_nonneg fun k _ =>
    mul_nonneg (w.nonneg k) ((w.physical_pairing_charge hp h).1 k))) (w.physical_charge hp h J hJ)

theorem physical_site_bound {i : Fin d} (hi : i ∈ T) {t₀ t₁ : ℕ} (ht : t₀ ≤ t₁)
    (hn : t₁ < n) {s : ℝ} (hs : ∀ k ∈ Icc t₀ t₁, s ≤ physicalStock S x k i) :
    (physicalPrice T z m t₁ i - physicalPrice T z m t₀ i) * s ≤ Γ := by
  rw [physicalPrice_interval hi ht,sum_mul]
  refine le_trans ?_ (w.physical_cut_charge hp h
    (univ.filter (fun k : Fin (n+1) => t₀ < k.val ∧ k.val ≤ t₁))
    (fun k hk => lt_of_le_of_lt (mem_filter.mp hk).2.2 hn))
  apply sum_le_sum
  intro k hk
  obtain ⟨hl,hu⟩ := (mem_filter.mp hk).2
  refine le_trans (mul_le_mul_of_nonneg_left (hs k (mem_Icc.mpr ⟨hl.le,hu⟩))
    (h.cuts k ⟨i,hi⟩)) ?_
  exact single_le_sum (f := fun j : T => m k j * physicalStock S x k j)
    (fun j _ => mul_nonneg (h.cuts k j) (physicalStock_nonneg hp k j.2)) (mem_univ (⟨i,hi⟩ : T))

theorem physical_jump_charge :
    (∑ t ∈ range (n-1), ∑ i ∈ T,
      (physicalPrice T z m (t+1) i - physicalPrice T z m t i) * physicalStock S x (t+1) i) ≤ Γ := by
  let f : Fin (n-1) → Fin (n+1) := fun t => ⟨t.val+1,by omega⟩
  have hf : Function.Injective f := fun u v huv =>
    Fin.ext (Nat.add_right_cancel (congrArg Fin.val huv : u.val+1 = v.val+1))
  have hj := w.physical_cut_charge hp h (univ.image f) (by
    intro k hk
    obtain ⟨t,_,rfl⟩ := mem_image.mp hk
    change t.val+1 < n
    omega)
  rw [sum_image hf.injOn] at hj
  rw [← Fin.sum_univ_eq_sum_range]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hj
  intro t _
  rw [← sum_finset_coe]
  apply sum_congr rfl
  intro i _
  rw [physicalPrice_step i.2 (by omega)]
  rfl

end VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords
