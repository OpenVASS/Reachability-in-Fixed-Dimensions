import Proofs.Upper.Padding
import Proofs.Upper.SearchWork
import Proofs.Complexity.Numerical

/-! Computing the cutoff and searching through it cost at most one call
at the same index with larger elementary padding. All constants here are
independent of the dimension and the instance. -/

namespace VASS.Ordinary

open Bounds Function

theorem cutoff_step {k : ℕ} (hk : 3 ≤ k) (c s : ℕ) :
    F 2 (cutoff k c s) ≤ cutoff k (c+1) s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact (F_index (by omega : 2 ≤ j) _).trans ((F_step j _).trans
    (F_mono _ ((F_ge _ _).trans (elementary_step c s))))

theorem cutoff_two {k : ℕ} (hk : 2 ≤ k) (c s : ℕ) :
    F 2 (cutoff k c s) ≤ cutoff k (c+1) s := by
  rcases hk.eq_or_lt with rfl | h
  · exact F_mono 2 (elementary_step c s)
  · exact cutoff_step h c s

theorem cutoff_ge (k c s : ℕ) : s+c ≤ cutoff k c s :=
  (elementary_ge _ _).trans (le_F _ _)

theorem padding_le (c s : ℕ) :
    paddingWork c s ≤ s+c+1 + c*(elementary c s+2)^5 := by
  apply Nat.add_le_add_left
  apply Numerical.sum_le
  intro i hi
  apply le_trans (Numerical.expansion_le 2 _)
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  rw [← iterate_succ_apply' (F 2) i]
  exact iterate_nat_le (le_F _) hi _

structure Parameters where
  k : ℕ
  s : ℕ
  above : 2 ≤ k
  below : k ≤ s

def clocks : Family Parameters :=
  ⟨fun c p => cutoff p.k c p.s,fun c p => cutoff_two p.above c p.s⟩

def budget (c k s : ℕ) :=
  treeBound s (cutoff k c s) + paddingWork c s + Numerical.expansion k (elementary c s)

/-- Polynomial and exponential estimates are charged against the same
family even when the exponent of a polynomial depends on the dimension. -/
theorem budget_uniform (c : ℕ) : ∃ b, ∀ k s, 2 ≤ k → k ≤ s →
    budget c k s ≤ cutoff k b s := by
  have hs : Within clocks Parameters.s := ⟨0,fun p => cutoff_ge p.k 0 p.s⟩
  have hk : Within clocks Parameters.k := hs.lower fun p => p.below
  have he : Within clocks (fun p => elementary c p.s) := ⟨c,fun p => le_F _ _⟩
  have hn : Within clocks (fun p => cutoff p.k c p.s) := ⟨c,fun _ => le_rfl⟩
  have h₂ : Within clocks (fun p => 2^p.s) := (Within.const 2).pow hs
  have h₁ := hs.add (.const 1)
  have hw : Within clocks (fun p => nodeBound p.s (cutoff p.k c p.s)) :=
    h₁.mul ((((h₂.add h₂).add (hs.mul ((hn.add (.const 1)).mul h₂))).add
      (.const 2)).pow (.const 4))
  have ht : Within clocks (fun p => treeBound p.s (cutoff p.k c p.s)) := (h₁.pow hn).mul hw
  have hp : Within clocks (fun p => paddingWork c p.s) :=
    (((hs.add (.const c)).add (.const 1)).add
      ((Within.const c).mul ((he.add (.const 2)).pow (.const 5)))).lower fun p => padding_le c p.s
  have hf : Within clocks (fun p => Numerical.expansion p.k (elementary c p.s)) :=
    ((hn.add (.const 2)).pow (((Within.const 2).mul hk).add (.const 1))).lower
      fun p => Numerical.expansion_le _ _
  obtain ⟨b,hb⟩ := (ht.add hp).add hf
  exact ⟨b,fun k s h g => hb ⟨k,s,h,g⟩⟩

theorem WitnessBound.search {P : ∀ d, Instance d → Prop} {j : ℕ → ℕ}
    (h : WitnessBound P j) (hj : ∀ d A, P d A → 3 ≤ j d ∧ j d ≤ A.size) :
    SearchBound P j := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := budget_uniform c
  refine ⟨c,b,fun d A ha => ⟨(A.decide_iff _ _).trans
    ⟨Short.reachable,hc d A ha⟩,?_⟩⟩
  apply le_trans _ (hb _ _ ((show 2 ≤ 3 by decide).trans (hj d A ha).1) (hj d A ha).2)
  exact Nat.add_le_add_right (Nat.add_le_add_right (A.search_work _) _) _

theorem EvenBound.search (h : EvenBound) : SearchBound evenCase floorIndex := by
  apply WitnessBound.search h
  intro d A ha
  have := A.width_le
  unfold evenCase at ha
  unfold floorIndex
  omega

theorem OddComponentBound.search (h : OddComponentBound) :
    SearchBound oddComponent floorIndex := by
  apply WitnessBound.search h
  intro d A ha
  have := A.width_le
  unfold oddComponent at ha
  unfold floorIndex
  omega

theorem CeilingBound.search (h : CeilingBound) : SearchBound allCases ceilingIndex := by
  apply WitnessBound.search h
  intro d A ha
  have := A.width_le
  unfold allCases at ha
  unfold ceilingIndex
  omega

theorem EvenBound.general_search (h : EvenBound) : SearchBound allCases ceilingIndex :=
  h.ceiling.search

end VASS.Ordinary
