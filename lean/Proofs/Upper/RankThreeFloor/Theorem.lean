import Proofs.Upper.RankThreeFloor.Cost

/-! At stock rank three a strict drop leaves planar stock. The
positive direction works on each remaining test subset. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain Redemption Linear.Ledger

variable {d L M P n a b i j r k p q s h B N T z c f g X : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}
    {l u v w : List (Arc d)} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}
    {α β : Config d} {m₁ m₂ : List (Stock d)} {k₁ k₂ n₁ n₂ : ℕ} {ν : ℕ → ℕ}

theorem rank_three_floor : RankThreeFloor := by
  intro e
  obtain ⟨u,hdrop⟩ := rank_omit
  obtain ⟨a,f,g,hplan⟩ := planar_interval
  obtain ⟨c,hac,hc⟩ := Piece.floor_cost a e u g
  refine ⟨c,f+1,?_⟩
  intro d L r s l j G A H S R x m α hd hl hv hg hsmall hw hs hr h₂ h₀ hdim hsign hb ho hx hp
    hnon hfloor htravel hR X ν
  let K := silentSpace H A.waiting
  let μ := fun v => selectionCost f r 1 (selectionCost a 3 1 L+s+v)
  let n := Piece.drops u d L (selectionCost e 3 1 L)
  let k := elementary g L
  have hM : Monotone μ := fun _ _ h => selectionCost.mono le_rfl le_rfl le_rfl
    (Nat.add_le_add_left h _)
  have sub (D : Finset (Fin d)) (hd' : D ⊆ S) (hrank : rankOn K D ≤ 2)
      (i j y t) (hj : j ≤ A.word.length) (ht : OfferedList G A i j t)
      (hy : y ∈ K) (hp' : Ledger.Paid D y t) : Selects G A D y i j t μ R k 1 := by
    obtain ⟨z,hz,hz'⟩ := hsign
    exact hplan G A H D R y t hd hl hv hg hw hs hr h₂ h₀ hrank
      ⟨z,hz,hz'.1,fun _ hi => hz'.2 _ (hd' hi)⟩ hj ht hy hp' hR
  have hall : Selects G A S x l j m μ R (n*k) n := by
    by_cases h : 0 < rankOn K S
    · obtain ⟨b,hn,he⟩ := hdrop H A.waiting S x m α _ hsmall h hx
        (silent_offers hg ho) hnon hp hfloor htravel
      have hgo : Piece.BelowRank G A K S μ R k :=
        fun D hD he => sub D hD.1 (by unfold K at *;omega)
      exact (Piece.omissions hgo hM hR he hb ho hp).relax (Nat.mul_le_mul_right _ hn)
        (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ hn)
    have h₁ : 1 ≤ n := Nat.succ_pos _
    exact (sub S (Finset.Subset.refl _) (by omega) l j x m hb ho hx hp).relax
      (Nat.le_mul_of_pos_left _ h₁) (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ h₁)
  obtain ⟨hn,ht⟩ := hc d L hd
  have h' : selectionCost a 3 1 L ≤ X := selectionCost.mono hac le_rfl le_rfl le_rfl
  have hμ (v) : μ v ≤ selectionCost f r 1 (X+s+v) :=
    selectionCost.mono le_rfl le_rfl le_rfl (Nat.add_le_add_right (Nat.add_le_add_right h' _) _)
  refine hall.relax ht (fun v => (hμ v).trans
    (selectionCost.mono (Nat.le_succ f) le_rfl le_rfl le_rfl)) ?_
  intro v
  rw [one_mul]
  exact (Nat.mul_le_mul_left _ (hμ v)).trans (selectionCost.product h₂
    (hn.trans (by omega : X ≤ X+s+v+f)))

end VASS.Ordinary.Raw.Terminal.Outer
