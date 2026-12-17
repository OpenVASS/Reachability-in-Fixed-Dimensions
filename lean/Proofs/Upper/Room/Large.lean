import Proofs.Upper.Room.Add
import Proofs.Upper.SlotRule.Sign

namespace VASS.Ordinary.Raw.Reward.Space

open Rounding Journey Travel
variable {d m L M N B D E F K T X H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {S U : Finset (Fin d)} {σ : ℤ}
    {C : Fin m → List (Arc d)} {n : Fin m → ℕ}

theorem large_unipolar (hi : ¬Silent G i) (hu : ¬BothSigns G i)
    (hC : Catalogue G C) (hn : ∀ t, q ≤ n t) :
    q ≤ (volume C n i).natAbs := by
  obtain ⟨f,hf,hf'⟩ := sign_choice hu
  unfold Silent at hi
  push Not at hi
  obtain ⟨u,hs,he⟩ := hi
  obtain ⟨t,rfl⟩ := hC.covers _ hs
  have ha (u : List (Arc d)) : (cost f u).natAbs = (effect u i).natAbs := by
    rcases hf with rfl|rfl <;> simp [cost,pairing,Eliminate.unit,ite_mul]
  have ht : (1 : ℤ) ≤ cost f (C t) := by
    have := ha (C t)
    have := hf' _ hs
    omega
  have hq : (q : ℤ) ≤ Linear.read (fun t => cost f (C t)) n := by
    calc
      _ ≤ (n t : ℤ) := Int.ofNat_le.mpr (hn t)
      _ ≤ cost f (C t) * (n t : ℤ) := le_mul_of_one_le_left (by omega) ht
      _ ≤ _ := Finset.single_le_sum (f := fun t => cost f (C t) * (n t : ℤ))
        (fun t _ => mul_nonneg (hf' _ (hC.simple t)) (by omega)) (Finset.mem_univ t)
  rw [prices] at hq
  have hh : (pairing f (volume C n)).natAbs = (volume C n i).natAbs := by
    rcases hf with rfl|rfl <;> simp [pairing,Eliminate.unit,ite_mul]
  omega

theorem large_other (h : Sector J π i j k σ F L) (hv : BoundUpdates J.graph L)
    (hC : Catalogue J.graph C) (hn : ∀ t, q ≤ n t)
    (hW : Walk J.graph J.start.pc W J.finish.pc) (hW' : W.length ≤ L)
    (he : Balance C W J.start J.finish n)
    (hq : height L T + L*L ≤ q) (hr : q ≤ π.total J.start J.finish)
    (hl : ¬Silent J.graph l) (hi : l ≠ i) (hj : l ≠ j) :
    height L T ≤ max (J.start.stock l) (J.finish.stock l) := by
  by_cases hu : BothSigns J.graph l
  · by_contra! hlt
    have hlt' : F * max (J.start.stock l) (J.finish.stock l) < distance J := by
      by_cases hF : F = 0
      · have := h.two.2.1.2
        rw [hF,zero_mul] at this ⊢
        exact this
      apply lt_of_lt_of_le _ h.near
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact (h.two.2.2.2 _ ⟨hu,hlt'⟩).elim hi hj
  have hv' := large_unipolar hl hu hC hn
  have hw := (effect_bound hW.subset l L (fun _ e => hv _ e l)).trans
    (Nat.mul_le_mul_right _ hW')
  have := he l
  omega

end VASS.Ordinary.Raw.Reward.Space
