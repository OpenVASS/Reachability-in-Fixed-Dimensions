import Proofs.Upper.SelectionStore.Cuts

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r k X Y : ℕ} {G w u v t : List (Arc d)}
    {W U S : Finset (Fin d)} {x : Row d} {H : Space d} {P : Portion d} {ps : List (Portion d)}

open Budget Function

theorem absorb_cuts (hr : 2 ≤ r) (hd : d ≤ X) (hL : L+1 ≤ X) (hc : c ≤ X) :
    (F r)^[c*(d+(L+1))] X ≤ (F (r+1))^[3] X := by
  have h₀ := (le_F 2 X).trans (F_index (by omega : 2 ≤ r+1) X)
  have h₁ : c*(d+(L+1)) ≤ F (r+1) (F (r+1) X) :=
    (F_two_mul (hc.trans h₀) ((F_two_add hd hL).trans (F_index (by omega) _))).trans
      (F_index (by omega) _)
  change _ ≤ F (r+1) (F (r+1) (F (r+1) X))
  exact iter_both (le_refl r) (Nat.le_succ_of_le h₁)
    (h₀.trans (le_F (r+1) _))

theorem selection_store : SelectionStore := by
  obtain ⟨c,hc⟩ := cut_budget
  obtain ⟨b,hb⟩ := release_cuts
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨a,ha⟩ := ((Bounds.Within.const 1).add e).mul (((e.add e).add e).elementary b)
  refine ⟨c+a+3,?_⟩
  intro d G W p q x w L V r X hl hv hr hd hL hV hM hx hw he hi
  have hW : W.card ≤ d := by simpa using Finset.card_le_univ W
  have high (k : ℕ) (hk : 2 ≤ k) (hR : rankOn (cycleSpace G) W ≤ k+1) :=
    hc G W p q x w L V k X d (L+1) hl hv hk hd hL hV hM (by omega) hw he hi hW
      (by omega) hR (.inr le_rfl)
  constructor
  · intro hR
    by_cases h : r = 2
    · subst r
      apply WithinCuts.grow (hb G W p q x w L V X hl hv hR hw he hi)
      have h₀ : (1+X)*elementary b (X+X+X) ≤ elementary a X := ha X
      have h₁ := Nat.mul_le_mul_left (1+X) (elementary_mono b
        (show d+L+V ≤ X+X+X by omega))
      exact ((plain_paid (k := 2) (t := X) le_rfl (by omega : a ≤ X)
        (h₁.trans h₀) le_rfl le_rfl)).trans
        (iter_both (le_refl 2) (by omega) le_rfl)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    have hk : 2 ≤ k := by omega
    exact (high k hk hR).grow ((absorb_cuts hk hd hL (by omega : c ≤ X)).trans
      (iter_both (le_refl (k+1)) (by omega) le_rfl))
  · intro hR
    exact (high r hr hR).grow (iter_both (le_refl r)
      (Nat.mul_le_mul (by omega) (by omega)) le_rfl)

end VASS.Ordinary.Raw.Terminal
