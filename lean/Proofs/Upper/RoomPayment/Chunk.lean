import Statements.RoomPayment
import Proofs.Upper.ActualLedger.Theorem

/-! The widened error is paid from the original ceiling. It does not enter the local access cost or the number of tests. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
    {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
    {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
    {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Scales

theorem ActualLedger.part_room {M T D N : ℕ} (ha : ActualLedger G H C E m)
    (hc : C.Good G s h U) (ht : T ≤ h) (hp : Payment G J C D M T m)
    (he : E ≤ N) (hd : D ≤ N) : Scales.Part G J C N M T := by
  obtain ⟨t,hu,hn,heq,hpaid⟩ := hp
  refine ⟨t,shared_peaks _ _ _ _ _ _ _ _ hc ht hu,hn,?_,?_⟩
  · intro i hi u v huv
    change t = u ++ v at huv
    have hsub : u.map Site.move <+: t.map Site.move := ⟨v.map Site.move,by rw [huv,List.map_append]⟩
    have h := hpaid _ hsub i hi
    change 0 ≤ (C.start.stock i : ℝ) + D + billSum u i at h
    have hd' : (D:ℝ) ≤ N := by exact_mod_cast hd
    linarith
  · intro i
    change |(C.start.stock i : ℝ) + (t.map Site.move).sum i - C.finish.stock i| ≤ N
    rw [heq]
    exact (ha.finish i).trans (by exact_mod_cast he)

theorem room_request (hh : RoomPayment d r) (b : ℕ) :
    ∃ a g, ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L P U : ℕ) (R : ℕ → ℕ) (p q k : ℕ),
      d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L →
      cycleSpace G ≤ H → SmallSpace H L → Supported J H → Responsive J H → 2 ≤ r → Monotone R →
      per_chunk d g n P ≤ k →
      Late G H J C P (elementary b (L+R p)) r (d+P+1) L (R p) (R q) U →
      Request d p q (per_chunk d g n P) (fun x y =>
        Scales.Part G J C (selectionCost a r k (L+R p+U)) (Scales.budget a r k L R x) (R y)) := by
  obtain ⟨e,he⟩ := actual_ledger
  obtain ⟨f,g,u,hf⟩ := hh b e
  let a := f+e+u+1
  refine ⟨a,g,?_⟩
  intro G H J C n L P U R p q k hd hp hd' hp' hl hv hg small hj hw hr hR hk h₀ i j z hi hj' hn
  have later : Late G H J C P (elementary b (L+R p)) r (d+P+1) L (R p) (R q) (R p+U) :=
    { h₀ with good := h₀.good.relax le_rfl le_rfl (Nat.le_add_left ..) }
  obtain ⟨m,hm⟩ := he G H C _ _ _ L hd' hl hv hg later.good
  have hw' : i + Scan.width d (elementary g n+1+z) ≤ j :=
    (Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right
      (by unfold per_chunk; omega) z)) i).trans hn
  obtain ⟨x,y,hxy,hpay⟩ := hf G H J C n L P _ _ _ m hd hp hd' hp' hl hg small hj hw hr
    (Nat.le_add_right ..) later hm R i j z hR (hR hi) (hR hj') hw'
  have hK : elementary g n + 1 ≤ k := by unfold per_chunk at hk; omega
  have hk' : 1 ≤ k := by omega
  have hc {t} (ht : t ≤ a) : elementary t (L+(R p+U)) ≤ selectionCost a r k (L+R p+U) := by
    rw [←Nat.add_assoc]
    exact selectionCost.pad hr hk' ht
  have hs := hR (hi.trans hxy.1)
  have hcost := selectionCost.mono (le_refl f) (le_refl r) hK (le_refl (L+R p+R x))
  have h := hcost.trans ((scale_cost hr hk'
    (by omega : L+R p+R x ≤ L+R x+(L+R x))).trans
    (selectionCost.mono (by unfold a; omega : f+1 ≤ a) le_rfl le_rfl le_rfl))
  refine ⟨x,y,hxy,?_⟩
  exact (hm.part_room later.good (hR (hxy.2.1.trans hj')) hpay
    (hc (by unfold a; omega)) (hc (by unfold a; omega))).relax le_rfl h le_rfl

end VASS.Ordinary.Raw.Terminal.Outer
