import Statements.SparePayment
import Proofs.Upper.SupplyStock.Cost
import Proofs.Upper.FreeSelection.Cost

/-! A common bound for the ratio of travel to the stock floor and for the number of pieces per unit of reserve. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
    {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
    {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
    {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Retain Redemption Linear.Ledger

variable {a b t' j D M X N : ℕ} {T : Finset (Fin d)}
    {cs ds us vs : List (Visit d P)} {V' : Visit d P} {x' : Stock d}

open Budget Bounds

def travelFactor (d n K D : ℕ) := n * ((K*D + requestCost d K n)*K^n)

theorem travel_factor_bound (c j : ℕ) : ∃ f, ∀ d P L K,
    let F := travelFactor d (L+1) K (ratio c d P (L+1) K)
    F + 2 * (elementary j (d+L)+1) * F + 1 ≤ elementary f (d+P+L+K) := by
  let base (i : ℕ × ℕ × ℕ × ℕ) := i.1 + i.2.1 + i.2.2.1 + i.2.2.2
  have h := elementary_start base
  have hd : Within (elementaryFamily base) (fun i => i.1) :=
    h.lower fun i => by unfold base; omega
  have hp : Within (elementaryFamily base) (fun i => i.2.1) :=
    h.lower fun i => by unfold base; omega
  have hl : Within (elementaryFamily base) (fun i => i.2.2.1) :=
    h.lower fun i => by unfold base; omega
  have hk : Within (elementaryFamily base) (fun i => i.2.2.2) :=
    h.lower fun i => by unfold base; omega
  have hn := hl.add (.const 1)
  have hm := ((Placed.chunkBound hd (hp.mul hp)).mul hp).mul hp
  have he := (((hd.add hn).add hm).elementary c).mul ((hn.mul hk).add (.const 1))
  have hr := ((hd.add hk).add (.const 2)).pow (hn.add (.const 1))
  have hf := hn.mul (((hk.mul he).add hr).mul (hk.pow hn))
  have hc := (Within.const 2).mul (((hd.add hl).elementary j).add (.const 1))
  obtain ⟨a,ha⟩ := (hf.add (hc.mul hf)).add (.const 1)
  exact ⟨a,fun d P L K => ha (d,P,L,K)⟩

theorem spare_cost (u c j v : ℕ) : ∃ a, v ≤ a ∧ ∀ d P L, d ≤ L → P ≤ L →
    let K := selectionCost u 3 1 L
    let M := selectionCost a 3 1 L
    let F := travelFactor d (L+1) K (ratio c d P (L+1) K)
    K ≤ M ∧ F ≤ M ∧
    ∀ t : ℕ, 1 ≤ t → 2*((elementary j (d+L)+1)*t)*F+1 ≤ M*t := by
  obtain ⟨f,hf⟩ := travel_factor_bound c j
  let a := u+4+1+f+2+v
  refine ⟨a,Nat.le_add_left ..,?_⟩
  intro d P L hd hp K M F
  have hr : 2 ≤ 3 := by decide
  have hk : L+u ≤ K := selectionCost.ge ..
  have h₀ : d+P+L+K ≤ 4*K := by omega
  have h₁ : d+P+L+K ≤ selectionCost (u+4+1) 3 1 L :=
    h₀.trans ((Nat.mul_le_mul_left 4 (selectionCost.mono (Nat.le_add_right u 4)
      le_rfl le_rfl le_rfl)).trans (selectionCost.product hr (by omega)))
  have h₂ : F + 2*(elementary j (d+L)+1)*F+1 ≤ M :=
    (hf d P L K).trans ((elementary_mono f h₁).trans
      (selectionCost.compose hr le_rfl (by unfold a;omega)))
  refine ⟨selectionCost.mono (by unfold a; omega) le_rfl le_rfl le_rfl,by omega,?_⟩
  intro t ht
  have he : 2*((elementary j (d+L)+1)*t)*F = (2*(elementary j (d+L)+1)*F)*t := by
    rw [← Nat.mul_assoc,Nat.mul_right_comm]
  rw [he]
  apply le_trans _ (Nat.mul_le_mul_right t h₂)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

end VASS.Ordinary.Raw.Terminal.Outer
