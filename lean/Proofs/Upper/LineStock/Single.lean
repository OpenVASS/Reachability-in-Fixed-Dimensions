import Statements.ShortStock
import Proofs.Upper.LineStock.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

variable {d n k B : ℕ} {H : Space d} {J : Finset (Fin d)}
  {α : Stock d} {m : Fin n → Stock d} {a b f : Fin n → ℝ} {x y t : ℝ}

theorem sparse_total (hm : ∀ i, m i ∈ H) :
    ∃ a, (∀ i, 0 ≤ a i) ∧ Times (dimension H) a ∧ ∑ i, rescale m a i = ∑ i, m i := by
  let v (i) : H := ⟨m i,hm i⟩
  obtain ⟨s,b,_,hc,hb,he⟩ := Conic.sparse univ v (fun _ => 1) (fun _ _ => zero_le_one)
  let a (i) := if i ∈ s then b i else 0
  refine ⟨a,?_,⟨s,hc,fun i hi => if_neg hi⟩,?_⟩
  · intro i
    by_cases hi : i ∈ s <;> simp [a,hi,hb]
  have hx := congrArg H.subtype he
  simp only [map_sum,map_smul,one_smul,Submodule.subtype_apply,v] at hx
  simpa only [rescale,a,ite_smul,zero_smul,← Finset.sum_filter,filter_mem_eq_inter,
    univ_inter] using hx

theorem Times.enlarge (ht : Times k a) (h : k ≤ B) : Times B a := by
  obtain ⟨s,hs,he⟩ := ht
  exact ⟨s,hs.trans h,he⟩

theorem one_position (ha : ∀ i, 0 ≤ a i) (ht : Times 1 a)
    (he : ∑ i, rescale m a i = ∑ i, m i) (hk : Keeps J α m) :
    ShortStock J α m a 1 := by
  refine ⟨ha,ht,he,?_,?_⟩
  · intro i
    have hf : (∑ k, variation (rescale m a k)) = variation (∑ k, rescale m a k) := by
      obtain ⟨s,hs,hb⟩ := ht
      rcases s.eq_empty_or_nonempty with h|⟨k,h⟩
      · have hv : a = 0 := by funext i;exact hb i (by simp [h])
        rw [hv]
        ext;simp [variation,rescale]
      have hz (j : Fin n) (hj : j ≠ k) : rescale m a j = 0 := by
        rw [rescale,hb j (fun hj' => hj (card_le_one.mp hs j hj' k h)),zero_smul]
      rw [sum_eq_single k, sum_eq_single k]
      · intro j _ hj;exact hz _ hj
      · simp
      · intro j _ hj;ext;simp [variation,hz j hj]
      · simp
    rw [hf,he,Finset.sum_apply]
    simp only [variation,Finset.sum_apply]
    exact Finset.abs_sum_le_sum_abs _ _
  intro i hi b
  obtain ⟨s,hs,hb⟩ := ht
  by_cases ht : ∃ k ∈ s, k.val < b
  · obtain ⟨k,hk',hl⟩ := ht
    have he' : beforeSum (rescale m a) b = ∑ j, rescale m a j := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ s
      · rw [card_le_one.mp hs j hj k hk',if_pos hl]
      simp [rescale,hb j hj]
    rw [he',he,← before_full m le_rfl]
    exact hk i hi n
  have hz : beforeSum (rescale m a) b = 0 := by
    apply sum_eq_zero
    intro k _
    split
    · rename_i hl
      simp [rescale,hb k (fun hk => ht ⟨k,hk,hl⟩)]
    rfl
  simpa [hz] using hk i hi 0

end VASS.Ordinary.Raw.Terminal
