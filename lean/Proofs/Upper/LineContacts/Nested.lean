import Proofs.Upper.LineContacts.Line

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}

theorem Contact.forward (hj : Contact J α m a i j) (hu : Contact J α m a i u)
    (hk : Contact J α m a i k) (hju : j < u) (huk : u < k)
    (hm : ∀ k, m k ∈ H) (hd : dimension H ≤ 2) (h : InOrder m a) :
    ∃ t : ℝ, 0 < t ∧ chord m a (u.val+1) (k.val+1) = t • chord m a (j.val+1) (u.val+1) := by
  obtain ⟨t,ht⟩ := line_factor (hj.small hm hd) (hj.line hu hm) (hu.line hk hm)
    (hu.distinct hju h)
  refine ⟨t,?_,ht.symm⟩
  by_contra! hn
  have h₁ : 0 < 1-t := by linarith
  let x := -t / (1-t)
  let y := 1 / (1-t)
  have hx : 0 ≤ x := div_nonneg (neg_nonneg.mpr hn) h₁.le
  have hx' : x ≤ 1 := (div_le_one h₁).mpr (by linarith)
  have hy : 0 < y := div_pos zero_lt_one h₁
  have hy' : y ≤ 1 := (div_le_one h₁).mpr (by linarith)
  have hz : x + y*t = 0 := by
    unfold x y
    rw [div_mul_eq_mul_div,one_mul,← add_div,neg_add_cancel,zero_div]
  have ho := h _ _ _ (Nat.succ_le_succ (Fin.le_def.mp hju.le))
    (Nat.succ_le_succ (Fin.le_def.mp huk.le)) x y hx hx' hy.le hy'
    (.inr ⟨hy,hk.nonempty huk⟩)
  unfold chord at ht
  apply ho
  rw [← ht,← mul_smul,← add_smul,hz,zero_smul]

theorem ordered_lines (hm : ∀ k, m k ∈ H) (hd : dimension H ≤ 2) (h : InOrder m a) :
    OrderedLines J α m a := by
  intro i j u v k hj hu hv hk hju huv hvk
  obtain ⟨x,hx,he⟩ : ∃ x : ℝ, 0 ≤ x ∧
      chord m a (j.val+1) (u.val+1) = x • chord m a (u.val+1) (v.val+1) := by
    rcases hju.eq_or_lt with rfl|he
    · exact ⟨0,le_rfl,by simp [chord]⟩
    obtain ⟨t,ht,he'⟩ := hj.forward hu hv he huv hm hd h
    exact ⟨t⁻¹,(inv_pos.mpr ht).le,by rw [he',inv_smul_smul₀ ht.ne']⟩
  obtain ⟨y,hy,hf⟩ : ∃ y : ℝ, 0 ≤ y ∧
      chord m a (v.val+1) (k.val+1) = y • chord m a (u.val+1) (v.val+1) := by
    rcases hvk.eq_or_lt with rfl|he
    · exact ⟨0,le_rfl,by simp [chord]⟩
    obtain ⟨t,ht,he'⟩ := hu.forward hv hk huv he hm hd h
    exact ⟨t,ht.le,he'⟩
  refine ⟨y+1+x,by linarith,?_⟩
  rw [add_smul,add_smul,one_smul,← he,← hf]
  unfold chord
  rw [sub_add_sub_cancel,sub_add_sub_cancel]

end StockPath
end VASS.Ordinary.Raw.Terminal
