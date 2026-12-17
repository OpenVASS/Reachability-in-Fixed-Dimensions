import Proofs.Upper.RequestStock.Back

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

/-- After reducing the entrance, make a fresh choice. The first plan
witnesses feasibility and the second protects the smaller entrance.
Carrying any extra stock then protects the actual entrance. -/
theorem renew (h : Retention G A P T K) (hc : C.Valid G A)
    (hr : Request T R (x+C.moves.sum) y) (ho : OfferedList G A C.first C.last q)
    (hb : Budget C.letter C.moves q) (hm : MeetsRequest T K x y q) :
    ∃ t, OfferedList G A C.first C.last t ∧ Budget C.letter C.moves t ∧
      MeetsRequest T K (reduce R x y q) y t := by
  obtain ⟨t,ht,hb',hg⟩ := h (replace C q) (valid_replace hc ho) (reduce R x y q) y
    (reduce_paid _ hm.paid hr.nonneg) hr.nonneg (reduce_exit _ hm.exit)
  exact ⟨t,ht,hb.trans hb',hg⟩

theorem signs (hr : R ⊆ T) (hx : Request T R x w) (hy : Request T R (x+p.sum) y)
    (ht : MeetsRequest T K w y t) : ∀ i ∈ R, (p.sum-t.sum) i ≤ 0 := by
  intro i hi
  have hg := ht.exit i (hr hi)
  rw [hy.exact_on _ hi,Pi.add_apply,Pi.add_apply,hx.exact_on _ hi] at hg
  exact sub_nonpos.mpr (le_of_add_le_add_left hg)

theorem actual (ht : MeetsRequest T K w y t) (hk : 1 ≤ K)
    (he : ∀ i ∈ T, w i ≤ z i) : MeetsRequest T K z y t :=
  ⟨ht.paid.mono he,fun i hi => (ht.exit i hi).trans (add_le_add (he _ hi) le_rfl),
    ht.cost,ht.protect.mono hk he⟩

theorem regular (ht : MeetsRequest T K z y t) (hg : Regular T K (z+t.sum) ds)
    (C : Visit d P) : Regular T K z (replace C t::ds) :=
  Regular.cons hg ht.protect
    (ht.cost.trans (mul_le_mul_of_nonneg_left (mass_le ht.exit) (Nat.cast_nonneg K)))

theorem cost_all (ha : 0 ≤ α) (hy : ∀ i ∈ T, 0 ≤ y i)
    (hc : mass T y ≤ requestCost d K n * α) (ht : travel T t ≤ K * mass T y)
    (hd : ∀ D ∈ ds, travel T D.moves ≤ requestCost d K n * α) (C : Visit d P) :
    ∀ D ∈ replace C t::ds, travel T D.moves ≤ requestCost d K (n+1) * α := by
  intro D hD
  rcases List.mem_cons.mp hD with rfl|hm
  · apply le_trans ht
    apply le_trans _ (price ha hc)
    have he := mass_nonneg hy
    nlinarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) ha]
  exact (hd D hm).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (requestCost.mono (Nat.le_succ _))) ha)

end Retain
end VASS.Ordinary.Raw.Terminal
