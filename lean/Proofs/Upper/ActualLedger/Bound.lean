import Proofs.Upper.OuterLetters.Theorem

/-! The entering data suffice for all tests per side. The old ceiling
enters the error allowance but does not enter the window count. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Budget Function

theorem scale_cost {X Y : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hx : X ≤ Y+Y) :
    selectionCost c r k X ≤ selectionCost (c+1) r k Y := by
  have hm : c*k + 1 ≤ (c+1)*k := by rw [Nat.succ_mul]; omega
  unfold selectionCost
  apply le_trans _ (iter_both (le_refl r) hm (le_refl (Y+(c+1))))
  rw [iterate_succ_apply]
  exact iter_both (le_refl r) le_rfl ((show X+c ≤ Y+(Y+(c+1)) by omega).trans
    ((F_two_add (Nat.le_add_right ..) le_rfl).trans (F_index hr _)))

def per_chunk (d g n P : ℕ) :=
  (elementary g n+1) + Fintype.card (Letter d P) + StockPath.contactCost d

theorem window_budget (d g : ℕ) : ∃ l, ∀ n P, d ≤ n → P ≤ n →
    let K := elementary l n + 1
    let T := per_chunk d g n P
    d+P+1 ≤ K ∧ T ≤ K ∧ (d+d)*T ≤ K := by
  obtain ⟨u,hu⟩ := letters_bound
  have e := elementary_start (id : ℕ → ℕ)
  have hu' := (e.add e).elementary u
  have h := (((e.elementary g).add (.const 1)).add hu').add (.const (StockPath.contactCost d))
  obtain ⟨l,hl⟩ := (((e.add e).add (.const 1)).add h).add ((e.add e).mul h)
  refine ⟨l,?_⟩
  intro n P hd hp K T
  let B := elementary g n + 1 + elementary u (n+n) + StockPath.contactCost d
  have he : n+n+1+B+(n+n)*B ≤ elementary l n := hl _
  have hh := (hu d P).trans (elementary_mono u (Nat.add_le_add hd hp))
  have ht : T ≤ B := by unfold T per_chunk B; omega
  have hm := Nat.mul_le_mul (Nat.add_le_add hd hd) ht
  unfold K
  omega

end VASS.Ordinary.Raw.Terminal.Outer
