import Proofs.Upper.PlanarStock.Position

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}

def trim (a : Fin n → ℝ) (l p r : ℕ) (x y : ℝ) :=
  a - x • (cut a p - cut a l) - y • (cut a r - cut a p)

theorem trim_left (h : l ≤ k.val) (h' : k.val < p) (hr : p ≤ r) :
    trim a l p r x y k = a k - x * a k := by
  simp [trim,cut,h',not_lt.mpr h,h'.trans_le hr]

theorem trim_right (h : p ≤ k.val) (h' : k.val < r) (hl : l ≤ p) :
    trim a l p r x y k = a k - y * a k := by
  simp [trim,cut,h',not_lt.mpr h,not_lt.mpr (hl.trans h)]

theorem trim_bounds (ha : ∀ k, 0 ≤ a k) (hl : l ≤ p) (hr : p ≤ r)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (k : Fin n) :
    0 ≤ trim a l p r x y k ∧ trim a l p r x y k ≤ a k := by
  rcases lt_or_ge k.val l with ht|ht
  · simp [trim,cut,ht,ht.trans_le hl,ht.trans_le (hl.trans hr),ha]
  rcases lt_or_ge k.val p with hp|hp
  · rw [trim_left ht hp hr]
    exact ⟨sub_nonneg.mpr (mul_le_of_le_one_left (ha _) hx'),
      sub_le_self _ (mul_nonneg hx (ha _))⟩
  rcases lt_or_ge k.val r with hs|hs
  · rw [trim_right hp hs hl]
    exact ⟨sub_nonneg.mpr (mul_le_of_le_one_left (ha _) hy'),
      sub_le_self _ (mul_nonneg hy (ha _))⟩
  simp [trim,cut,not_lt.mpr hs,not_lt.mpr hp,not_lt.mpr ht,ha]

theorem trim_strict (hl : l ≤ p) (hr : p ≤ r)
    (h : (0 < x ∧ (active a l p).Nonempty) ∨ (0 < y ∧ (active a p r).Nonempty)) :
    ∃ k, trim a l p r x y k < a k := by
  rcases h with ⟨hx,k,hk⟩|⟨hy,k,hk⟩
  · obtain ⟨hu,hv,ha⟩ := active_iff.mp hk
    exact ⟨k,by rw [trim_left hu hv hr];exact sub_lt_self _ (mul_pos hx ha)⟩
  obtain ⟨hu,hv,ha⟩ := active_iff.mp hk
  exact ⟨k,by rw [trim_right hu hv hl];exact sub_lt_self _ (mul_pos hy ha)⟩

theorem trim_pos (m : Fin n → Stock d) (a : Fin n → ℝ) (l p r s : ℕ) (x y : ℝ) :
    pos m (trim a l p r x y) s = pos m a s -
      x • (pos m a (min s p) - pos m a (min s l)) -
      y • (pos m a (min s r) - pos m a (min s p)) := by
  simp only [trim,pos_sub,pos_smul,pos_cut]

end StockPath
end VASS.Ordinary.Raw.Terminal
