import Proofs.Upper.ActualLedger.Bound
import Proofs.Upper.ActualLedger.Free

/-! Every request for a last chunk splits according to the actual prefix debits. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Scales

theorem last_request (hh : HardPayment d r) (b : ℕ) :
    ∃ a g, ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L P U : ℕ) (R : ℕ → ℕ) (p q k : ℕ),
      d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L →
      cycleSpace G ≤ H → Supported J H → Responsive J H → 2 ≤ r → Monotone R →
      per_chunk d g n P ≤ k →
      Late G H J C P (elementary b (L+R p)) r (d+P+1) L (R p) (R q) U →
      Request d p q (per_chunk d g n P) (fun x y =>
        Scales.Part G J C (selectionCost a r k (L+R p+U)) (Scales.budget a r k L R x) (R y)) := by
  obtain ⟨e,he⟩ := actual_ledger
  obtain ⟨f,g,hf⟩ := hh b e
  obtain ⟨u,hu⟩ := free_payment
  let a := f+u+e+1
  refine ⟨a,g,?_⟩
  intro G H J C n L P U R p q k hd hp hd' hp' hl hv hg hj hw hr hR hk h₀ i j z hi hj' hn
  obtain ⟨m,hm⟩ := he G H C _ _ _ L hd' hl hv hg h₀.good
  let E := elementary e (L+U)
  have hK : elementary g n + 1 ≤ k := by unfold per_chunk at hk; omega
  have hk' : 1 ≤ k := by omega
  have hc : E ≤ selectionCost a r k (L+R p+U) :=
    (elementary_mono e (by omega : L+U ≤ L+R p+U)).trans
      (selectionCost.pad hr hk' (by unfold a; omega))
  have toPart {v t x y : ℕ} (hab : v+1 ≤ a) (ht : t ≤ k)
      (hxy : WindowLeft d i j z x y)
      (hpay : Payment G J C E (selectionCost v r t (L+R p+R x)) (R y) m) :
      Scales.Part G J C (selectionCost a r k (L+R p+U)) (Scales.budget a r k L R x) (R y) := by
    have hs := hR (hi.trans hxy.1)
    have hm' := selectionCost.mono (show v ≤ v from le_rfl) (le_refl r) ht
      (le_refl (L+R p+R x))
    have h := hm'.trans ((scale_cost hr hk'
      (by omega : L+R p+R x ≤ L+R x+(L+R x))).trans
      (selectionCost.mono hab le_rfl le_rfl le_rfl))
    exact (hm.part h₀.good (hR (hxy.2.1.trans hj')) hpay).relax hc h le_rfl
  have width {w : ℕ} (h : w ≤ per_chunk d g n P) : i + Scan.width d (w+z) ≤ j :=
    (Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right h z)) i).trans hn
  by_cases hfree : Ledger.FreeOrder (J \ C.waiting) (opening C E) m
  · obtain ⟨x,y,hxy,hpay⟩ := hu G H J C L P _ r _ _ _ _ _ m hd' hp' hl hg hw hr h₀ hm
      hfree R i j z hR (width (by unfold per_chunk; omega))
    exact ⟨x,y,hxy,toPart (by unfold a; omega) hk' hxy hpay⟩
  obtain ⟨x,y,hxy,hpay⟩ := hf G H J C n L P _ _ U m hd hp hd' hp' hl hg hj hw hr h₀ hm
    hfree R i j z hR (hR hi) (hR hj') (width (by unfold per_chunk; omega))
  exact ⟨x,y,hxy,toPart (by unfold a; omega) hK hxy hpay⟩

end VASS.Ordinary.Raw.Terminal.Outer
