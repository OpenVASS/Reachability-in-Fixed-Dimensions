import Proofs.Upper.NestedScan.Sides

/-! The last update pays for converting the two lists to an actual
scan. The now fixed error still uses only the original ceiling. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z M N : ℕ}

open Scales

variable {D : ℕ → ℕ} {F : Journey d} {l : ℕ} {T : Track d l}

theorem scan_stable :
    Stable (fun M h => HasScan F H J W V T P M h E) :=
  fun hm hh hp => hp.relax hm hh le_rfl

theorem nested_sweep (a : ℕ) :
    ∃ c, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
      (J W V : Finset (Fin d)) (H : Space d) (L P U : ℕ) (R : ℕ → ℕ)
      (p q z r k N : ℕ),
      d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
      W ⊆ J → V ⊆ J → A.Cut F W V (R p) (R q) U →
      T.Realizes F.graph A.first A.middle A.last H P → 3 ≤ r → 1 ≤ k → Monotone R →
      EachLater F.graph J A.left (selectionCost a r k (L+R p+U)) a (r-1)
        (Scales.budget a r k L R) R p q N →
      EachLater (back F.graph) J A.right (selectionCost a r k (L+R p+U)) a (r-1)
        (Scales.budget a r k L R) R p q N →
      (d+d)*N ≤ k → p + Scan.width d (k+z) ≤ q →
      ∃ i j, WindowLeft d p q z i j ∧
        let M := selectionCost c r k (L+R i)
        NestedWindows d c (r-1) (M*M) M (R j)
          (fun Y t => HasScan F H J W V T P Y t (selectionCost c r k (L+R p+U))) := by
  obtain ⟨v,hv⟩ := licensed_rule
  have he := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := (he.add he).elementary v
  obtain ⟨g,hg⟩ := (he.add he).mul he
  obtain ⟨u,hu⟩ := selectionCost.pack a 0
  let c := a+b+2+g+u
  refine ⟨c,?_⟩
  intro d l F A T J W V H L P U R p q z r k N hd hp hl hf hG hj hw hw' hs ht hr hk hR
    hleft hright hn hq
  have h' := (Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hn z)) p).trans hq
  obtain ⟨i,j,hij,h⟩ := share_sides hs (Scales.budget_mono _ _ _ _ hR) hR hleft hright h'
  let Y := selectionCost a r k (L+R i)
  let M := selectionCost c r k (L+R i)
  have hY : L+R i ≤ Y := (Nat.le_add_right ..).trans (selectionCost.ge ..)
  have hM : Y ≤ M := selectionCost.mono (by unfold c;omega) le_rfl le_rfl le_rfl
  have hc : (d+d)*(Y*Y) ≤ M*M := by
    have hd' : d ≤ Y := by omega
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul _ hM
    apply (Nat.mul_le_mul_right Y (Nat.add_le_add hd' hd')).trans
    have h₁ : (Y+Y)*Y ≤ elementary g Y := hg Y
    exact h₁.trans (selectionCost.compose (by omega) hk (by unfold c;omega))
  have hL : L ≤ L+R p+U := by omega
  have hE : L + d*(U + selectionCost a r k (L+R p+U)) ≤ selectionCost c r k (L+R p+U) :=
    (Nat.add_le_add hL (Nat.mul_le_mul (hd.trans hL)
      (Nat.add_le_add (Nat.le_add_left ..) le_rfl))).trans
      ((hu r k (L+R p+U) (by omega) hk).2.trans
        (selectionCost.mono (by unfold c;omega) le_rfl le_rfl le_rfl))
  refine ⟨i,j,hij,?_⟩
  apply NestedWindows.relax _ scan_stable le_rfl hc hM le_rfl
  apply h.enlarge (by omega) (b := b) (by unfold c;omega) scan_stable
  intro m B t hm h₀ hb' hh
  have hl' : L+R i ≤ m := hY.trans hm
  have hm' : m ≤ B := (Nat.le_add_right ..).trans ((elementary_ge ..).trans hb')
  exact hv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hG hj hw hw'
    (hs.relax (hR hij.1) (h₀.trans (hR hij.2.1)) le_rfl) ht
    (side hs.left hh.1) (side hs.right hh.2)
    ((elementary_mono v (Nat.add_le_add_right hl' m)).trans
      ((show elementary v (m+m) ≤ elementary b m from hb m).trans hb')) hm' hE

end VASS.Ordinary.Raw.Terminal.Outer
