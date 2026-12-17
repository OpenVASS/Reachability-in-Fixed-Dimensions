import Statements.RankSelection
import Proofs.Upper.NestedReply.Theorem

/-! Keep the test count as a coefficient in the resulting bound on
sites. Two plans then combine by addition at every level, without
any dependence of the iteration constant on the recursion depth. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

theorem stable :
    Stable (fun M t => Service G A T x a b M t (k*M^j) m) :=
  fun hm ht hh => hh.relax hm ht (Nat.mul_le_mul_left k (Nat.pow_le_pow_left hm j))

namespace Plan

theorem relax (hp : Plan G A T x a b m c j k L h)
    (hc : c ≤ f) (hk : k ≤ n) (hl : L ≤ M) (ht : t ≤ h) :
    Plan G A T x a b m f j n M t := by
  apply (NestedWindows.relax hp stable hc hk hl ht).map
  exact fun _ _ _ _ h' => h'.relax le_rfl le_rfl (Nat.mul_le_mul_right _ hk)

theorem fixed (hp : Service G A T x a b L h N m) (hn : N ≤ k*L^j) :
    Plan G A T x a b m c j k L h :=
  NestedWindows.fixed stable (hp.relax le_rfl le_rfl hn)

theorem single (hp : Service G A T x a b L h L m) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Plan G A T x a b m c j k L h :=
  fixed hp ((Nat.le_self_pow (by omega : j ≠ 0) L).trans (Nat.le_mul_of_pos_left _ hk))

theorem append (h₁ : Plan G A T x a i m₁ c j k L h)
    (h₂ : Plan G A T (x+m₁.sum) l b m₂ c j n L h) (hi : i ≤ l) :
    Plan G A T x a b (m₁++m₂) c j (k+n) L h := by
  apply (NestedWindows.pair h₁ h₂ stable).map
  intro M H _ _ hh
  rw [Nat.add_mul]
  exact (hh.1.mono le_rfl hi).append hh.2

theorem restore (hp : Plan G A D x a b m c j k L h)
    (hf : FreeOrder (T \ D) x m) : Plan G A T x a b m c j k L h :=
  NestedWindows.map hp fun _ _ _ _ h => h.restore hf

theorem lift (hp : Plan K C T x a b m c j k L h) (o : OfferStore G A K C)
    (hb : b ≤ C.word.length) : Plan G A T x a b m c j k L h :=
  NestedWindows.map hp fun _ _ _ _ h => o.service hb h

theorem step (hj : 2 ≤ j)
    (go : ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → p + Scan.width d (k+z) ≤ q →
      ∃ i l, WindowLeft d p q z i l ∧
        let M := selectionCost c j 1 (L+R i)
        Plan G A T x a b m c (j-1) (k*M) M (R l)) :
    Plan G A T x a b m c j k L h := by
  apply (NestedWindows.step hj).mpr
  intro R p q z hR _ hw
  obtain ⟨i,l,h₁,h₂⟩ := go R p q z hR hw
  refine ⟨i,l,h₁,?_⟩
  apply NestedWindows.map h₂
  intro N t hm _ hs
  apply hs.relax le_rfl le_rfl
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ N*N^(j-1) := Nat.mul_le_mul_right _ hm
    _ = N^j := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]

end Plan

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
