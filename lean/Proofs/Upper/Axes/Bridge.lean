import Proofs.Upper.Axes.Adjust

/-! Shorten a control walk modulo D. Its new effect is small. Adjust
the entry marking to the preimage of the target under this effect,
then execute the entire chosen walk with the reserved credit. -/

namespace VASS.Ordinary

theorem bridge : Bridge := by
  intro d G Q V D L B x y hb hd ha he N hx hy hx' hy'
  obtain ⟨w,hw,hm⟩ := he
  obtain ⟨u,hu,hl,hg⟩ := Access.shorten G Q D hd (fun a e => (hb a e).1) _ _ _ hw
  have hv (i) : (effect u i).natAbs ≤ V*N := by
    rw [Nat.mul_comm]
    exact (effect_bound hu.subset i V (fun a e => (hb a e).2 i)).trans
      (Nat.mul_le_mul_right _ hl)
  let t := fun i => ((y.stock i : ℤ) - effect u i).toNat
  have ht (i) : (t i : ℤ) = y.stock i - effect u i := by
    have := hy i
    have := hv i
    exact Int.toNat_of_nonneg (by omega)
  have h₀ (i) : V*L+V*N ≤ t i := by
    have := ht i
    have := hv i
    have := hy i
    omega
  have h₁ : Linear.Bounded (B+V*N) t := by
    intro i
    have := ht i
    have := hv i
    have := hy' i
    omega
  have h₂ (i) : (x.stock i : ℤ) ≡ t i [ZMOD (D : ℤ)] := by
    rw [ht]
    have e := (hm i).sub (hg i).symm
    rwa [add_sub_cancel_right] at e
  obtain ⟨v,hv',hv''⟩ := Axis.adjust hb hd ha hx (fun i => (Nat.le_add_right _ _).trans
    (h₀ i)) (hx'.mono (Nat.le_add_right _ _)) h₁ h₂
  let z : Config d := ⟨x.pc,t⟩
  have hz : Depth.Deep (0+V*u.length) z := by
    rw [Nat.zero_add]
    exact fun i => (Nat.mul_le_mul_left V hl).trans ((Nat.le_add_left _ _).trans (h₀ i))
  obtain ⟨r,hr,hq,_⟩ := Depth.pay (x := z) hu hb hz
  have e : r = y := by
    refine Config.eq hq (fun i => Int.ofNat_inj.mp ?_)
    rw [hr.effect_eq]
    change (t i : ℤ) + _ = _
    rw [ht,sub_add_cancel]
  subst r
  exact ⟨v++u,hv'.append hr,List.length_append.le.trans (Nat.add_le_add hv'' hl)⟩

variable {d D : ℕ} {G : List (Arc d)} {x x' y y' : Config d}
    {u v w : List (Arc d)}

theorem Aligned.access (hw : Run G x w y) (hu : Run G x u x') (hv : Run G y' v y)
    (hp : x'.pc = x.pc) (hq : y'.pc = y.pc) (hn : Access.Neutral D u)
    (hm : Access.Neutral D v) : Aligned G D x' y' := by
  refine ⟨w,by rw [hp,hq];exact hw.walk,fun i => ?_⟩
  have hs : (x'.stock i : ℤ) ≡ x.stock i [ZMOD (D : ℤ)] := by
    rw [hu.effect_eq]
    simpa only [add_zero] using (hn i).add_left (x.stock i : ℤ)
  have ht : (y.stock i : ℤ) ≡ y'.stock i [ZMOD (D : ℤ)] := by
    rw [hv.effect_eq]
    simpa only [add_zero] using (hm i).add_left (y'.stock i : ℤ)
  rw [hw.effect_eq i] at ht
  exact (hs.add_right _).trans ht

end VASS.Ordinary
