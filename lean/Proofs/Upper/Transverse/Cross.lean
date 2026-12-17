import Proofs.Upper.Transverse.Theorem
import Statements.IntervalCut

namespace VASS.Ordinary.Raw.Reward.Transverse

open Chain Travel Journey
variable {d L M N B D E F K T X R H W P Q S A U V Y Z p q r b : ℕ} {J : Journey d}
    {G H' w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {x y z a : Config d} {σ : ℤ}

theorem hit {g : ℤ} (h : w ⊆ G) (hv : BoundUpdates G L) (hσ : σ.natAbs = 1)
    (hg : 0 ≤ g) (he : g ≤ gain k σ w) :
    ∃ u v, w = u++v ∧ g ≤ gain k σ u ∧ gain k σ u ≤ g+L := by
  induction w generalizing g with
  | nil =>
    simp [gain] at he
    exact ⟨[],[],rfl,by simp [gain,he],by simp [gain];omega⟩
  | cons e w ih =>
    have hp : (gain k σ [e]).natAbs ≤ L := by
      rw [gain_abs hσ];simpa using hv e (h List.mem_cons_self) k
    have hm := gain_append σ [e] w k
    simp only [List.singleton_append] at hm
    by_cases h₁ : g ≤ gain k σ [e]
    · exact ⟨[e],w,rfl,h₁,by omega⟩
    obtain ⟨u,v,hu,h₂,h₃⟩ := ih (g := g-gain k σ [e]) (List.cons_subset.mp h).2
      (by omega) (by omega)
    refine ⟨[e]++u,v,by simp [hu],?_,?_⟩ <;> rw [gain_append] <;> omega

theorem divide (hw : Run G x w y) (hv : BoundUpdates G L) (hσ : σ.natAbs = 1)
    (ht : T+L+(T+L)+N ≤ gain k σ w) :
    ∃ u m v a b, w = u++m++v ∧ Run G x u a ∧ Run G a m b ∧ Run G b v y ∧
      T ≤ gain k σ u ∧ gain k σ u ≤ T+L ∧
      T ≤ gain k σ v ∧ gain k σ v ≤ T+L ∧ (N : ℤ) ≤ gain k σ m := by
  obtain ⟨u,v,rfl,h₁,h₂⟩ := hit (g := T) (k := k) hw.walk.subset hv hσ (by omega) (by omega)
  rw [gain_append] at ht
  obtain ⟨a,hu,hv'⟩ := hw.cut
  obtain ⟨m,v,rfl,h₃,h₄⟩ := hit (g := gain k σ v-(T+L)) (k := k) hv'.walk.subset
    hv hσ (by omega) (by omega)
  rw [gain_append] at h₃ h₄ ht
  obtain ⟨b,hm,hv'⟩ := hv'.cut
  exact ⟨u,m,v,a,b,(List.append_assoc ..).symm,hu,hm,hv',h₁,h₂,by omega,by omega,by omega⟩

end VASS.Ordinary.Raw.Reward.Transverse
