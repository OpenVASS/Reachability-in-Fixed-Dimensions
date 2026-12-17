import Proofs.Upper.Variation.Fence
import Statements.Variation

namespace VASS.Ordinary.Raw.Reward.Range

open Chain Travel Journey
variable {d L M N B D E F K T X R H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

theorem cut (hl : G.length ≤ L) (hv : BoundUpdates G L) (hp : π.Proper G)
    (hσ : σ.natAbs = 1) (hn : ¬ Repeatable (unpaid π G) i k σ)
    (hu : Run G x u y) (hv' : Run G y v z)
    (hi : Limited G x (u++v) i B) (hr : π.total x z ≤ r)
    (hg : 0 ≤ gain k σ (u++v)) :
    (effect u k).natAbs ≤ charge L B r ∧ (effect u i).natAbs ≤ B := by
  have hp' := price_sub hp hu hv'
  have h₁ : Limited G x u i B := by
    rintro a b c rfl ha
    exact hi a (b++v) c (List.append_assoc ..) ha
  have h₂ : Limited G y v i B := by
    rintro a b c rfl ha
    exact hi (u++a) b c (List.append_assoc ..).symm (hu.append ha)
  have h₃ := gain_le hl hv hp hσ hn hu h₁ (hp'.1.trans hr)
  have h₄ := gain_le hl hv hp hσ hn hv' h₂ (hp'.2.trans hr)
  rw [gain_append] at hg
  have h₅ := h₁ [] _ _ rfl (.nil _)
  have h₆ := h₂ [] _ _ rfl (.nil _)
  have := hu.effect_eq i
  rw [← gain_abs hσ]
  omega

def variation (L M r : ℕ) :=
  let b := fence L * (1+r+M)
  Chart.multiplier L * (1+b+charge L b r+r)

theorem effects (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hp : π.Proper G) (hs : π.Small L) (ho : Opposite G π i j L)
    (hσ : σ.natAbs = 1) (hn : ¬ Repeatable (unpaid π G) i k σ)
    {C : Chart d} (hc : C.Valid G π i k L)
    (hw : Run G x w y) (hr : π.total x y ≤ r)
    (hi : x.stock i ≤ M) (hj : x.stock j ≤ M) (hg : 0 ≤ gain k σ w) :
    Variation w (variation L M r) := by
  have hlim := limit hd hl hv hp hs ho hw hr hi hj
  rintro u v rfl l
  obtain ⟨z,hu,hv'⟩ := hw.cut
  obtain ⟨hk,hi'⟩ := cut hl hv hp hσ hn hu hv' hlim hr hg
  have hh := Chart.estimate hd hl hv hs.1 (hc.small k) (hc.small l)
    (hc.stride l) (hc.fee l) (i := i) (j := k) (l := l)
    (fun w h => by obtain ⟨p,hp⟩ := h.1;exact hc.closed hp l) hu.walk
  have hh' := Chart.combine hh hc.pos (hc.small l) (hc.stride l) (hc.fee l)
    (Chart.cost_le hu hp hs)
  have hm := (price_sub hp hu hv').1.trans hr
  exact hh'.trans (Nat.mul_le_mul_left _ (by omega))

end VASS.Ordinary.Raw.Reward.Range
