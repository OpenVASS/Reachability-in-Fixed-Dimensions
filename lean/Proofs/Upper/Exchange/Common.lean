import Statements.ExactExchange
import Mathlib.Combinatorics.Pigeonhole

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset
variable {I : Type} [Fintype I] {x h l g : I → ℤ} {N a b : ℕ}
    {s t u v : Finset I} {f : I → Pick}

omit [Fintype I] in
theorem common (h : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ N) (hs : exceptions N < s.card) :
    ∃ a ≤ N, ∃ u ⊆ s, u.card = N ∧ ∀ i ∈ u, g i = a := by
  have h₁ (i) (hi : i ∈ s) : (g i).toNat ∈ range (N+1) := by
    rw [mem_range];have := h i hi;omega
  obtain ⟨a,ha,ht⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to h₁
    (n := N) (by simpa [exceptions] using hs)
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq ht.le
  refine ⟨a,Nat.le_of_lt_succ (mem_range.mp ha),u,hu.trans (filter_subset ..),hc,?_⟩
  intro i hi
  obtain ⟨he,hg⟩ := mem_filter.mp (hu hi)
  have := h i he
  omega

theorem many (hb : ∀ i, g i ≤ N) (hr : (surplus N : ℤ) < ∑ i, g i) :
    exceptions N + N < (univ.filter fun i => 0 < g i).card := by
  let t := univ.filter fun i => 0 < g i
  have he : (∑ i, g i) ≤ (t.card : ℤ)*N := by
    have h₁ (i : I) (_ : i ∈ univ) : g i ≤ if 0 < g i then (N : ℤ) else 0 := by
      split
      · exact hb i
      · omega
    apply (sum_le_sum h₁).trans
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  by_contra! hn
  have hh : t.card*N ≤ surplus N := Nat.mul_le_mul_right _ hn
  exact hr.not_ge (he.trans (by exact_mod_cast hh))

theorem boxes (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ N) (hs : exceptions N < s.card)
    (hb : ∀ i, x i ≤ N) (hr : (surplus N : ℤ) < ∑ i, x i) :
    ∃ u v : Finset I, u ⊆ s ∧ Disjoint u v ∧ u.Nonempty ∧
      (∀ i ∈ u, g i = v.card) ∧ ∀ i ∈ v, x i = u.card := by
  classical
  obtain ⟨a,ha,t,ht,he,h₁⟩ := common hg hs
  let P := univ.filter fun i => 0 < x i
  have hP : exceptions N + N < P.card := many hb hr
  have h₂ : exceptions N < (P \ t).card :=
    lt_of_lt_of_le (by omega : exceptions N < P.card - t.card) (le_card_sdiff _ _)
  have h₃ (i : I) (hi : i ∈ P \ t) : 0 ≤ x i ∧ x i ≤ N :=
    ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2.le,hb i⟩
  obtain ⟨b,hb',q,hq,hq',h₄⟩ := common h₃ h₂
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (hb'.trans he.ge)
  obtain ⟨v,hv,hd⟩ := exists_subset_card_eq (ha.trans hq'.ge)
  have hq₀ : 0 < N := by
    by_contra! h
    exact hr.not_ge (by
      have hh := sum_le_sum (s := (univ : Finset I)) (fun i _ => hb i)
      simpa [show N = 0 by omega,surplus] using hh)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < q.card by omega)
  have hb₀ := (mem_filter.mp (mem_sdiff.mp (hq hi)).1).2
  rw [h₄ _ hi] at hb₀
  refine ⟨u,v,hu.trans ht,disjoint_left.mpr (fun _ hm hn =>
      (mem_sdiff.mp (hq (hv hn))).2 (hu hm)),card_pos.mp (by omega),?_,?_⟩
  · intro i hi;rw [hd,h₁ _ (hu hi)]
  · intro i hi;rw [hc,h₄ _ (hv hi)]

end VASS.Ordinary.Raw.Reward.Layers
