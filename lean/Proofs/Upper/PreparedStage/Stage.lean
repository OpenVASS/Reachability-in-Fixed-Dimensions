import Proofs.Upper.PreparedStage.Elementary

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

variable {G T V : ℕ → ℕ}
    {U : ℕ}

def setup (k i j U z c : ℕ) (G T V : ℕ → ℕ) : Setup := ⟨k,rows i j,U,z,c,G,V,T⟩

theorem Table.make (ht : Table d k j (rows i j) U (slots i) z G T V)
    (h₁ : Checks i j L B x x U) (h₂ : Checks i j L B z z c)
    (h₃ : Checks i j L B z c m) (hl : L ≤ U) (hu : U ≤ z) (hz : z ≤ c) (hc : c ≤ m) :
    ReadyStage d k i j L B m (setup k i j U z c G T V) := by
  let S := setup k i j U z c G T V
  have hval : S.Valid d j (slots i) :=
    ⟨(by decide : 1 ≤ 100).trans h₁.large,Nat.le_add_right ..,h₂.peaks,ht.shorten,
      ht.removal,ht.mono,ht.advance⟩
  refine ⟨h₃.space,?_⟩
  intro C hm E he M
  have hpow : PowerData S d (slots i) C :=
    ⟨(by decide : 4 ≤ 100).trans (h₃.large.trans hm),h₃.count.trans hm,h₃.rows.trans hm,
      ((hu.trans hz).trans hc).trans hm,hc.trans hm,
      fun i hi => (ht.ends i hi.le).trans ((hz.trans hc).trans hm)⟩
  let D := rayLimit (slots i) S.rows U M c E
  have hp : S.Prepared d j i (i+1) (i+1) E M D (pricePower C E M) :=
    ⟨hval,h₁.count.trans (hu.trans hz),Nat.le_add_left ..,hz,
      power_cutoff S _ _ _ E M hpow,le_rfl,he⟩
  have ho := (Nat.add_le_add (Nat.mul_le_mul_left (i+1) hu)
    (Nat.mul_le_mul_left (i+1) hu)).trans h₂.old
  have hv : Level S d i j (i+1) L B E M D (pricePower C E M) :=
    ⟨hp,Nat.le_succ _,hl,h₁.copy,h₁.equations,ho,h₂.new⟩
  refine ⟨⟨D,rfl,hv⟩,?_,?_,?_,Nat.cast_le.mpr h₃.compare,Nat.cast_le.mpr h₃.rate,
    Nat.cast_le.mpr h₃.charge⟩
  · exact_mod_cast h₃.large
  · change 1+2*((i+1:ℕ):ℝ) ≤ m
    exact_mod_cast h₃.width
  change 2*((start 0 i L B 0 0 0).expense:ℝ)+2 ≤ m
  exact_mod_cast h₃.expense

end CI

end VASS.Ordinary.Travel.Pricing
