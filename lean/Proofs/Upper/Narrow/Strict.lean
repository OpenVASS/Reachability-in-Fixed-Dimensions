import Proofs.Upper.Narrow.Width
import Proofs.Upper.Mixed.Theorem

namespace VASS.Ordinary.Raw.Reward.Narrow

open Chain Travel Journey
variable {d L M N B D E F K T X R H p q r b : ℕ} {J : Journey d}
    {G H' W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

open Plane Store

def rate (π : Raw.Price d) (k : Fin d) (σ : ℤ) (M : ℕ) : Row d :=
  fun i => ((M*M+1 : ℕ) : ℤ)*π.row i - σ * Eliminate.unit k i

def size (M : ℕ) := (M*M+1)*M + 1 + M*M

theorem rate_cost : cost (rate π k σ M) w =
    ((M*M+1 : ℕ) : ℤ) * cost π.row w - gain k σ w := by
  have hh := Eliminate.pair_unit k (effect w)
  unfold cost pairing rate gain
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [show ∑ j, Eliminate.unit k j * effect w j = effect w k from hh]

theorem rate_bound (hp : π.Small M) (hσ : σ.natAbs = 1) (l : Fin d) :
    (rate π k σ M l).natAbs ≤ size M := by
  have hh : (Eliminate.unit k l).natAbs ≤ 1 := by unfold Eliminate.unit;split <;> simp
  apply le_trans _ (Nat.le_add_right _ (M*M))
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,hσ,one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (hp.1 l)) hh

theorem strict_cost (hp : π.Proper G) (hσ : σ.natAbs = 1)
    (hn : ¬Repeatable (unpaid π G) i k σ)
    {C : Chart d} (hc : C.Valid G π i k L)
    (hw : Walk G p w p) (hi : effect w i = 0)
    (he : (effect w k).natAbs ≤ M*M) :
    effect w = 0 ∨ 0 < cost (rate π k σ M) w := by
  have h₀ : 0 ≤ cost π.row w := by have := hp.walk hw;omega
  rw [rate_cost]
  rcases h₀.eq_or_lt with h|h
  · have h₁ : gain k σ w ≤ 0 := le_of_not_gt fun e =>
      hn ⟨_,_,zero_walk hp hw (by rw [← h,zero_add]),hi,e⟩
    rw [← h,mul_zero]
    rcases h₁.eq_or_lt with h'|h'
    · have hk : effect w k = 0 := by have := gain_abs hσ w k;omega
      left
      have := hc.unique hw (.nil _) ⟨[],.nil _⟩ (by simp [hi]) (by simp [hk]) (by simp [h.symm])
      simpa using this
    · right;omega
  · have h₁ : ((M*M+1 : ℕ) : ℤ) ≤ ((M*M+1 : ℕ) : ℤ) * cost π.row w :=
      le_mul_of_one_le_right (by omega) (by omega)
    have := gain_abs hσ w k
    right;omega

theorem stored_strict (hs : H' ⊆ Exchange.box G i B)
    (hp : π.Proper G) (hσ : σ.natAbs = 1)
    (hn : ¬Repeatable (unpaid π G) i k σ)
    {C : Chart d} (hc : C.Valid G π i k L)
    (hl : H'.length ≤ M) (hv : BoundUpdates H' M) (hw : SimpleCycle H' w) :
    effect w = 0 ∨ 0 < cost (rate π k σ M) w := by
  obtain ⟨p,hr⟩ := hw.1
  have hi := cycle_zero hs hr
  rw [cost,Eliminate.pair_unit] at hi
  have he := strict_cost hp hσ hn hc (project_walk hs hr) (by rw [projection];exact hi)
    (M := M) (by rw [projection];exact hw.size hl hv _)
  rwa [cost,projection] at he

end VASS.Ordinary.Raw.Reward.Narrow
