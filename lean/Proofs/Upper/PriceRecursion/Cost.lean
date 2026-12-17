import Proofs.Upper.PriceRecursion.Layers

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

open Raw.Terminal

theorem next_level (c x : ℕ) : F 3 (selectionCost c 3 1 x) ≤ selectionCost (c+1) 3 1 x := by
  unfold selectionCost
  rw [Nat.mul_one,Nat.mul_one,iterate_succ_apply']
  exact F_mono _ (iterate_nat_mono (F_mono _) _ (by omega))

def envelope : Family ℕ :=
  ⟨fun c x => selectionCost c 3 1 x,
    fun c x => (F_index (by decide : 2 ≤ 3) _).trans (next_level c x)⟩

theorem repeat_cost (hx : x ≤ z) (hb : b ≤ z) (n : ℕ) :
    (elementary b)^[n] x ≤ (F 2)^[(b+2)*n] z := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [iterate_succ_apply',Nat.mul_succ,Nat.add_comm,iterate_add_apply]
    exact Budget.plain_paid le_rfl hb le_rfl ih (Budget.grow ..)

theorem loop (b : ℕ) (hf : Within envelope f) (hg : Within envelope g) :
    Within envelope (fun x => (elementary b)^[f x] (g x)) := by
  obtain ⟨c,hc⟩ := ((Within.const b).add ((Within.const (b+2)).mul hf)).add hg
  refine ⟨c+1,?_⟩
  intro x
  have hh : b+(b+2)*f x+g x ≤ selectionCost c 3 1 x := hc x
  refine (repeat_cost (by omega : g x ≤ selectionCost c 3 1 x)
    (by omega : b ≤ selectionCost c 3 1 x) (f x)).trans ?_
  exact (iterate_nat_le (le_F 2)
    (by omega : (b+2)*f x ≤ selectionCost c 3 1 x+1) _).trans (next_level c x)

def cap (a x : ℕ) := (elementary a)^[2*x+1] x

def amount (a x : ℕ) := expanded a (cap a x) (2*x+1) x

theorem paid (a : ℕ) : Within envelope (amount a) := by
  have h : Within envelope id := ⟨0,fun _ => le_rfl⟩
  have ht := ((Within.const 2).mul h).add (.const 1)
  exact loop a ((loop a ht h).pow ht) h

end CI

end VASS.Ordinary.Travel.Pricing
