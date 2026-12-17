import Proofs.Upper.PositiveReply.Opening

/-! Absorb the number of sites once, at the last update of a plan.
The local size bounds the depth, so this processing is elementary. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}
variable {U E F₀ : ℕ} {J : Finset (Fin d)}

theorem site_cost : ∃ b, ∀ Y, Y+Y*Y*Y^Y ≤ elementary b Y := by
  have h := elementary_start (id : ℕ → ℕ)
  exact h.add ((h.mul h).mul (h.pow h))

theorem Plan.sites (hs : Plan G A T x a b m c j k L h)
    (hj : 2 ≤ j) (hd : j ≤ L) (hk : k ≤ L*L)
    (hu : ∀ Y, Y+Y*Y*Y^Y ≤ elementary u Y) (hc : c+u+2 ≤ f) :
    NestedWindows d f j (L*L) L h (fun N t => Service G A T x a b N t N m) := by
  apply NestedWindows.relax _ Alphabet.service_stable le_rfl hk le_rfl le_rfl
  apply NestedWindows.enlarge hs hj hc Alphabet.service_stable
  intro Y N H hL _ hN hx
  have hm := (hu Y).trans hN
  have hy : Y ≤ N := (Nat.le_add_right ..).trans hm
  have hv := hd.trans hL
  have hn : k * Y^j ≤ N := by
    apply le_trans _ ((Nat.le_add_left ..).trans hm)
    exact Nat.mul_le_mul (hk.trans (Nat.mul_le_mul hL hL))
      (Nat.pow_le_pow_right (by omega) hv)
  exact hx.relax hy le_rfl hn

def First (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (x : Stock d)
    (m : List (Stock d)) (n L r s c f g : ℕ) :=
  ∀ R : ℕ → ℕ, Monotone R →
    Choice G A T x 0 A.word.length m c (r-1)
      (fun B => price f (L+L*L+s+B)) R (elementary g n+1) 1

theorem first_reply (c f e u : ℕ) :
    ∃ w, ∀ {d r n L s h U g : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (x : Stock d) (m : List (Stock d)),
      3 ≤ r → r ≤ L → C.Good G s h (s+U) →
      ActualLedger G H C (elementary e (L+(s+U))) m →
      (∀ i ∈ J \ C.waiting, x i ≤ opening C (elementary u (L+(s+U))) i) →
      First G C (J \ C.waiting) x m n L r s c f g →
      NestedReply G J C n L r s h U w g := by
  obtain ⟨b,hb⟩ := site_cost
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨v,hv⟩ := ((h.add (h.mul h)).add h).add h
  let w := c+b+2+f+v+1+e+u
  refine ⟨w,?_⟩
  intro d r n L s h U g G H J C x m hr hL hg hm hx hc R p q z hR hs ht K hn
  obtain ⟨i,l,hxy,hpay⟩ := hc R hR p q z hn
  have hk : 1 ≤ K := Nat.succ_pos _
  have hcost : price f (L+L*L+s+R i) ≤ selectionCost w r K (L+R i) := by
    have h₁ : L+L*L+s+R i ≤ elementary v (L+R i) := by
      have hs' := hs.trans (hR hxy.1)
      have hm := Nat.mul_le_mul (Nat.le_add_right L (R i)) (Nat.le_add_right L (R i))
      apply le_trans _ (hv (L+R i))
      change L+L*L+s+R i ≤ (L+R i)+(L+R i)*(L+R i)+(L+R i)+(L+R i)
      omega
    exact (expand_cost (by decide : 2 ≤ 3) le_rfl h₁).trans
      (selectionCost.mono (by unfold w;omega) hr hk le_rfl)
  have hn' {t} (ht : t ≤ w) : elementary t (L+(s+U)) ≤ selectionCost w r K (L+s+U) := by
    rw [←Nat.add_assoc]
    exact selectionCost.pad (by omega) hk ht
  have hM : r-1 ≤ selectionCost w r K (L+R i) := by
    exact (show r-1 ≤ L+R i+w by omega).trans (selectionCost.ge ..)
  refine ⟨i,l,hxy,?_⟩
  rw [one_mul] at hpay
  apply ((hpay.relax le_rfl hcost hcost le_rfl).sites (by omega) hM
    (Nat.le_mul_of_pos_left _ (by omega)) hb (by unfold w;omega)).map
  intro N t _ ht' hs'
  obtain ⟨l,hl',hn₀,heq,hp''⟩ := hs'
  have pay : Payment G J C (elementary u (L+(s+U))) N t m :=
    ⟨l,hl',hn₀,heq.1,hp''.mono hx⟩
  exact part_reply (hm.part_room hg (ht'.trans ((hR hxy.2.1).trans ht)) pay
    (hn' (by unfold w;omega)) (hn' (by unfold w;omega)))

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
