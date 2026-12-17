import Proofs.Upper.SelectionStore.Drop

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r k X Y : ℕ} {G w u v t : List (Arc d)}
    {W U S : Finset (Fin d)} {x : Row d} {H : Space d} {P : Portion d} {ps : List (Portion d)}

open Budget Function

theorem cut_budget :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (W : Finset (Fin d)) (p q : ℕ)
      (x : Row d) (w : List (Arc d)) (L V r X m k : ℕ),
      G.length ≤ L → BoundUpdates G V → 2 ≤ r →
      d ≤ X → L+1 ≤ X → V ≤ X → L*V ≤ X → c ≤ X →
      Walk G p w q → Legal W x w → (∀ i ∈ W, x i ≤ X) →
      W.card ≤ m → 1 ≤ k → rankOn (cycleSpace G) W ≤ r+1 →
      (rankOn (cycleSpace G) W ≤ r ∨ L+1 ≤ k) →
      WithinCuts G W p q x w ((F r)^[c*(m+k)] X) := by
  obtain ⟨c,h⟩ := selection_rank
  refine ⟨c+1,?_⟩
  intro d G W p q x w L V r X m k hl hv hr hd hL hV hM hx hw he ha hW hk hR hk'
  induction m using Nat.strong_induction_on generalizing X p w W x k with
  | h m ih =>
    let N := (F r)^[c*k] X
    let Y := (F r)^[(c+1)*k] X
    have hyn : N+V ≤ Y := by
      have h₀ : V ≤ N := hV.trans (grow ..)
      have h₁ : F r N ≤ Y := by
        unfold Y N
        rw [Nat.add_mul,one_mul,Nat.add_comm (c*k),iterate_add_apply]
        exact iterate_nat_le (le_F r) hk _
      exact (F_two_add le_rfl h₀).trans ((F_index hr _).trans h₁)
    have hxy : X ≤ Y := grow ..
    have bound {u t} (hu : Walk G p u t) (hu' : Legal W x u) (hn : ¬StrictCover G W p u) :
        Travel.Below W x u N := by
      have hh := h G W p t x u L V r X hl hv hr hd hL hV hM (by omega) hu hu' ha hn
      rcases hk' with ht|ht
      · exact (hh.1 ht).mono (Finset.Subset.refl _)
          (iter_both (le_refl r) (Nat.le_mul_of_pos_right c hk) le_rfl)
      exact (hh.2 hR).mono (Finset.Subset.refl _)
        (iter_both (le_refl r) (Nat.mul_le_mul_left c ht) le_rfl)
    rw [Nat.mul_add,iterate_add_apply]
    have hy : Y ≤ (F r)^[(c+1)*m] Y := grow ..
    by_cases hc : StrictCover G W p w
    · obtain ⟨u,v,t,o,U,rfl,ht,hs,hp⟩ := Portion.next_bound hv hw he hc bound
      have hU := Finset.card_lt_card hs
      have hR' : rankOn (cycleSpace G) U ≤ r :=
        Nat.le_of_lt_succ ((hp.rank_drop hs).trans_le hR)
      have hs' : Legal U (x + effect u) t :=
        fun a b he' i hi => (legal_cut he).2 a b he' i (hs.1 hi)
      have hA : ∀ i ∈ U, (x + effect u) i ≤ Y :=
        fun i hi => (hp.bound.exit i (hs.1 hi)).trans (Int.ofNat_le.mpr hyn)
      obtain ⟨T,ps,hps,hc',_,_⟩ := ih U.card (hU.trans_le hW) (W := U) (p := o) (X := Y)
        (x := x + effect u) (w := t) (k := 1) (hd.trans hxy)
        (hL.trans hxy) (hV.trans hxy) (hM.trans hxy) (hx.trans hxy) ht hs' hA le_rfl
        le_rfl (Nat.le_succ_of_le hR') (.inl hR')
      have hl' := hps.grow (iter_both (le_refl r)
        (Nat.mul_le_mul_left (c+1) (show U.card+1 ≤ m by omega)) le_rfl)
      have h' := Portions.cons (hp.grow (hyn.trans hy)) hl'
      refine ⟨T,_,h',?_,h'.inside,h'.surviving ?_⟩
      · rw [List.length_cons];omega
      · exact fun i hi => (ha i hi).trans (Int.ofNat_le.mpr (hxy.trans hy))
    · exact (WithinCuts.last hw he (bound hw he hc)).grow
        ((Nat.le_add_right ..).trans (hyn.trans hy))

end VASS.Ordinary.Raw.Terminal
