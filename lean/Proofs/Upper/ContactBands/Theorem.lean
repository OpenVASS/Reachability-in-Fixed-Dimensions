import Proofs.Upper.ContactBands.Word

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}
variable {V E N B M : ℕ} {τ : Fin n → Fin V} {I : Finset (Fin d)}
variable {X Y A C z q g o t₀ t₁ : ℕ} {F W : Finset (Fin d)}
    {U R : ℕ → ℕ} {score : ℕ → Fin d → ℕ}
    {P : ℕ → ℕ → Fin n → Stock d → Prop}

theorem work_bound (d q N : ℕ) (hn : 2*N+1 ≤ 3^d) :
    (4*N+1)*work d q ≤ work d (q+1) := by
  unfold work
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

theorem store_next (hi : i ∈ W \ F) : (W \ insert i F).card < (W \ F).card := by
  apply card_lt_card
  refine ⟨sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _),?_⟩
  exact fun hs => (mem_sdiff.mp (hs hi)).2 (mem_insert_self _ _)

theorem by_rows (h : Labels W m score U P) (hm : Monotone R) (ha : ∀ k, 0 ≤ a k)
    (ht : ∀ {V : ℕ} (τ : Fin n → Fin V) (l r : ℕ),
      ∃ N, Decisions m a τ ((J.card*V+1)*(2*d)) l r N ∧ 2*N+1 ≤ 3^J.card)
    (hf : F ⊆ W) (hN : (W \ F).card < q)
    (hs : SmallThrough score F r (R A)) (hr : r ≤ n) :
    Pays m a P U R A l r (work d q) := by
  induction q generalizing A l r F with
  | zero => omega
  | succ q ih =>
    have hr' : Restart W F m a score P U R A r (work d q) := by
      intro i hi v hv b hb he j _
      have hf' : insert i F ⊆ W := insert_subset (mem_sdiff.mp hi).1 hf
      have hn' : (W \ insert i F).card < q :=
        (store_next hi).trans_le (Nat.le_of_lt_succ hN)
      apply ih hf' hn' _ (hv.trans hr)
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact he
      exact (h.readings hv k).trans ((hs k hk).trans (hm hb))
    obtain ⟨τ,hτ⟩ := h.pools F hf r hr (R A) hs
    have hp : Permits W F m a score P τ (R A) r :=
      fun u v hu hv he Y hy θ hθ => hτ u v hu hv he Y hy a ha θ hθ
    obtain ⟨N,h₀,hn⟩ := ht τ l r
    have hq : 0 < work d q := Nat.pow_pos (by omega)
    have hj : J.card ≤ d := by simpa using card_le_univ J
    exact (h₀.pay h hm ha hp hr' hq).enlarge
      (work_bound d q N (hn.trans (Nat.pow_le_pow_right (by decide) hj)))

theorem contact_bands : ContactBands := by
  intro d n H J W α m score U R P b c z hd hm hk h hr hw
  obtain ⟨a,ha,ht⟩ := contact_selection H J α m hd hm hk
  have hf : (W \ (∅ : Finset (Fin d))).card < d+1 := by
    simpa using Nat.lt_succ_of_le (card_le_univ W)
  have hs : SmallThrough score ∅ n (R b) := by simp [SmallThrough]
  obtain ⟨x,y,hxy,N,hn,hN⟩ :=
    by_rows h hr ha.positive ht (empty_subset W) hf hs le_rfl (l := 0) b c z le_rfl hw
  exact ⟨x,y,hxy,a,N,ha,hn,hN⟩

end StockPath
end VASS.Ordinary.Raw.Terminal
