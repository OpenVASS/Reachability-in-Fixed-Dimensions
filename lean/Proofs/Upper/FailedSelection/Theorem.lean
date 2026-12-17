import Proofs.Upper.FailedSelection.Combine

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

open Budget

theorem Private.cap : ∃ c, ∀ d L X, d ≤ L → L ≤ X →
    routeCap d L X ≤ elementary c X ∧ privateCount d L X ≤ elementary c X := by
  obtain ⟨a,ha⟩ := Placed.cost_ceiling
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := (e.add (.const 1)).mul ((e.add (.const 2)).pow e)
  refine ⟨a+b,fun d L X hd hL => ?_⟩
  have h₁ : routeCap d L X ≤ elementary a X :=
    (Nat.le_add_right ..).trans (ha d L X 0 hd hL).1
  have h₂ : privateCount d L X ≤ elementary b X :=
    (Nat.mul_le_mul (Nat.succ_le_succ hL)
      (Nat.pow_le_pow_right (by omega : 0 < X+2) (hd.trans hL))).trans (hb X)
  exact ⟨h₁.trans (elementary_index (by omega) _),h₂.trans (elementary_index (by omega) _)⟩

theorem failed_selection : FailedSelection := by
  obtain ⟨c,hc⟩ := private_sites
  obtain ⟨u,hu⟩ := Private.cap
  refine ⟨c+u+2,?_⟩
  intro d G H A L s B r T n hd hl hv hg hw hs hr hn hp M a b ha hb m ho
  obtain ⟨τ,hτ⟩ := hc G H A L s B r T n hd hl hv hg hw hs hr hn hp
  let X := selectionCost c r 1 (L+s+B)
  have hX : L ≤ X := (show L ≤ L+s+B+c by omega).trans (selectionCost.ge ..)
  obtain ⟨h₁,h₂⟩ := hu d L X hd hX
  have h₃ : elementary u X ≤ M := selectionCost.compose hr le_rfl le_rfl
  obtain ⟨t,ht,hN,hc⟩ := Private.combine τ Finset.univ hτ ha hb
    (fun _ _ _ => Finset.mem_univ _) ho
  rw [Finset.card_univ,Fintype.card_fin] at hN
  exact ⟨t,ht.relax (h₁.trans h₃) le_rfl,hN.trans (h₂.trans h₃),hc,hc.bill⟩

end VASS.Ordinary.Raw.Terminal
