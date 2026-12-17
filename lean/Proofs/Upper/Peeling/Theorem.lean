import Proofs.Upper.Peeling.Protect

namespace VASS.Ordinary.Raw.Reward.Layers

open Peel

theorem peeling : Peeling := by
  intro n L T p q X Y d g m hp hq hs hg hv hm
  let a := offset T p X
  let N := (a+offset T q Y).toNat
  let z := clamp a N d m
  let P := Peel.cut n N d m z
  let r := fun k => m k-P.2.2 k
  obtain ⟨x,y,hx,hy,hxy⟩ := stock (z := z) (d := d) (m := m)
    (N := N) (X := X) (Y := Y) (T := T) hp hq rfl a rfl rfl
  have h₁ (k) (hk : k < n) : P.2.2 k ≤ m k ∧ (d k = 0 → P.2.2 k = m k) :=
    counts hs (a := a) rfl hk
  have hr (k) (hk : k < n) : m k = r k + P.2.2 k := (Nat.sub_add_cancel (h₁ k hk).1).symm
  have he (k) (hk : k ≤ n) : score d m k = score d r k + ((z k : ℤ)-z 0) := by
    have ht : score d P.2.2 k = (z k : ℤ)-z 0 :=
      height hs (N := N) (m := m) (a := a) rfl hk
    rw [← ht,← score_add]
    exact score_eq hk hr
  have h := Peel.guard hp hq (N := N) rfl rfl hx hy he
  have hz : z 0 ≤ N := ceiling ..
  obtain ⟨h₃,h₄⟩ := starting n d m hz
  refine ⟨_,inferInstanceAs (Fintype (Fin N ⊕ Losses n d m)),family n N d m z,x,y,r,
    correct hs hg hv (a := a) rfl,h,by unfold residual;omega,?_,?_⟩
  · intro k hk
    have h₅ (j) (hj : j < n) (he : d j = 0) : r j = 0 := by
      unfold r;rw [(h₁ j hj).2 he,Nat.sub_self]
    have := Peel.bound hp hq hs hm h h₅ hk
    unfold residual
    omega
  · intro Q
    exact ⟨by change X = x+p*P.1;unfold P;rw [h₃,hx],
      by change Y = y+q*P.2.1;unfold P;rw [h₄,hy],hr⟩

end VASS.Ordinary.Raw.Reward.Layers
