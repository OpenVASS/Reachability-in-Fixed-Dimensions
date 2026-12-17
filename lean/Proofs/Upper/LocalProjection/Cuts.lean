import Proofs.Upper.LocalProjection.Height

/-! After a release each component still satisfies the same projected
rank cap on the smaller set of waiting sites. Each stage costs a constant
number of iterations independently of the size of the product. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}

namespace LocalProjection

open Budget Function

theorem cuts (hr : 2 ≤ r) (h : Heights.PaidRank c r)
    (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (hd : d ≤ X) (hL : L+1 ≤ X) (hV : V ≤ X) (hM : L*V ≤ X) (hx : c+5 ≤ X)
    (hw : Walk G p w q) (he : Legal W α w) (ha : ∀ i ∈ W, α i ≤ X)
    (hW : W.card ≤ m) (hR : ∀ i, rankOn (cycleSpace (Slot.inside G i)) W ≤ r) :
    WithinCuts G W p q α w ((F r)^[(c+1)*(m+1)] X) := by
  induction m using Nat.strong_induction_on generalizing X p w W α with
  | h m ih =>
    let N := (F r)^[c] X
    let Y := (F r)^[c+1] X
    have hyn : N+V ≤ Y := by
      rw [show Y = F r N from iterate_succ_apply' _ _ _]
      exact (F_two_add le_rfl (hV.trans (grow ..))).trans (F_index hr _)
    have hxy : X ≤ Y := grow ..
    have bound {u t} (hu : Walk G p u t) (hu' : Legal W α u) (hn : ¬StrictCover G W p u) :
        Travel.Below W α u N :=
      Heights.local_height h hl hv hd hL hV hM hx hu hu' ha hn hR
    rw [Nat.mul_succ,iterate_add_apply]
    have hy : Y ≤ (F r)^[(c+1)*m] Y := grow ..
    by_cases hc : StrictCover G W p w
    · obtain ⟨u,v,t,o,D,rfl,ht,hs,hp⟩ := Portion.next_bound hv hw he hc bound
      have hD := Finset.card_lt_card hs
      have hs' : Legal D (α + effect u) t :=
        fun a b he' i hi => (legal_cut he).2 a b he' i (hs.1 hi)
      have hA : ∀ i ∈ D, (α + effect u) i ≤ Y :=
        fun i hi => (hp.bound.exit i (hs.1 hi)).trans (Int.ofNat_le.mpr hyn)
      obtain ⟨T,ps,hps,hc',_,_⟩ := ih D.card (hD.trans_le hW) (W := D) (p := o) (X := Y)
        (α := α + effect u) (w := t) (hd.trans hxy)
        (hL.trans hxy) (hV.trans hxy) (hM.trans hxy) (hx.trans hxy) ht hs' hA le_rfl
        (fun i => (rankOn_mono _ hs.1).trans (hR i))
      have hl' := hps.grow (iter_both (le_refl r)
        (Nat.mul_le_mul_left (c+1) (show D.card+1 ≤ m by omega)) le_rfl)
      have h' := Portions.cons (hp.grow (hyn.trans hy)) hl'
      refine ⟨T,_,h',?_,h'.inside,h'.surviving ?_⟩
      · rw [List.length_cons];omega
      exact fun i hi => (ha i hi).trans (Int.ofNat_le.mpr (hxy.trans hy))
    exact (WithinCuts.last hw he (bound hw he hc)).grow
      ((Nat.le_add_right ..).trans (hyn.trans hy))

end LocalProjection
end VASS.Ordinary.Raw.Terminal
