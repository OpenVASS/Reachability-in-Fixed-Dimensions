import Proofs.Upper.PairReturn.Local

/-! Select the pieces of a visit in chronological order. A later
piece uses the old entry at its first cut, and a componentwise allowance
covers any earlier positive residuals. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s t : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

theorem PairPieces.nonneg (ht : PairPieces H D I L x p n c) : ∀ l ∈ D, 0 ≤ c l := by
  induction ht with
  | nil => exact fun _ _ => le_rfl
  | cons _ _ hc _ _ ih => exact fun l hl => add_nonneg (hc l hl) (ih l hl)

theorem PairPieces.pick
    (ht : PairPieces (silentSpace H A.waiting) D C.letter L x p n c)
    (hk : 1 ≤ K) (hl : G.length ≤ M) (hv : BoundUpdates G M)
    (hg : cycleSpace G ≤ H) (hz : ∃ z ∈ silentSpace H A.waiting, Available D z)
    (hr : ∀ T ⊆ D, T.card = 2 → Retention G A P T K)
    (hc : C.Valid G A) (ha : PoolAt G A C)
    (hi : C.first ≤ i) (hj : j ≤ C.last)
    (ho : OfferedList G A i j p) (hp : Ledger.Paid D x p) :
    ∃ w, AtPeaks G A M h i j w ∧ w.length ≤ n * pairCost d K L ∧
      Budget C.letter p (w.map Site.move) ∧ Ledger.Paid D (x+c) (w.map Site.move) ∧
      ∀ l ∈ D, (p.sum-(w.map Site.move).sum) l ≤ c l := by
  induction ht generalizing i with
  | nil =>
    cases ho with
    | nil hij =>
      exact ⟨[],.nil hij,Nat.zero_le _,exact_budget _ (.refl _),by simpa using hp,by simp⟩
  | @cons x p q R n c b hR hf hn he ht ih =>
    obtain ⟨k,hik,hkj,ho₁,ho₂⟩ := offered_split ho
    obtain ⟨w,hw,hw',hb,hp',he'⟩ := pair_pick (h := h) hk hl hv hg hz hr hc ha
      hi hik (hkj.trans hj) ho₁ hp.first hR hf hn he
    obtain ⟨w',hw₁,hw₂,hb',hq',hf'⟩ := ih (hi.trans hik) ho₂ hp.last
    refine ⟨w++w',hw.append hw₁,?_,?_⟩
    · rw [List.length_append,Nat.succ_mul,Nat.add_comm (n * pairCost d K L)]
      exact Nat.add_le_add hw' hw₂
    rw [List.map_append]
    have h₀ : Ledger.Paid D (x+c) (w.map Site.move) :=
      hp'.mono (fun l hl => le_add_of_nonneg_right (hn l hl))
    refine ⟨combine_budgets hb hb',paid_join ht.nonneg he' h₀ hq',?_⟩
    intro l hl
    rw [List.sum_append,List.sum_append,add_sub_add_comm]
    exact add_le_add (he' l hl) (hf' l hl)

end VASS.Ordinary.Raw.Terminal.Redemption
