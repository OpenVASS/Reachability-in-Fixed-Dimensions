import Proofs.Upper.LineStock.Single

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

variable {d n k B : ℕ} {H : Space d} {J : Finset (Fin d)}
  {α : Stock d} {m : Fin n → Stock d} {a b f : Fin n → ℝ} {x y t : ℝ}

theorem ShortStock.enlarge (h : ShortStock J α m a k) (hb : k ≤ B) : ShortStock J α m a B :=
  {h with count := h.count.enlarge hb}

theorem stock_compression : StockCompression := by
  intro d n H J α m hm hk
  have h₁ (hd : dimension H ≤ 1) : ∃ a, ShortStock J α m a 1 := by
    obtain ⟨a,ha,ht,he⟩ := sparse_total hm
    exact ⟨_,one_position ha (ht.enlarge hd) he hk⟩
  refine ⟨h₁,?_⟩
  rintro (hd|hl)
  · obtain ⟨a,ha⟩ := h₁ hd
    exact ⟨_,ha.enlarge (by omega)⟩
  obtain ⟨a,ha⟩ := line_stock H J α m hm hk hl
  exact ⟨a,ha.nonnegative,ha.count,ha.total,ha.variation.le,ha.paid⟩

variable {t₀ : List (Chunk d)} {C : Chunk d} {D : Finset (Fin d)}

theorem Directions.small (h : Directions H J B t₀) (hc : C ∈ t₀)
    (hd : D ⊆ J \ C.waiting) (hr : rankOn (silentSpace H C.waiting) D ≤ 1) :
    Compressible (silentSpace H C.waiting) D := by
  rcases Nat.eq_zero_or_pos (rankOn (silentSpace H C.waiting) D) with he|he
  · exact .inr (.inl he)
  exact .inr (.inr ((projection_ranks.2.2 _ _ _ _ h C hc D hd).2 (le_antisymm hr he)))

end VASS.Ordinary.Raw.Terminal
