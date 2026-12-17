import Proofs.Upper.PreparedStage.Bounds

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

variable {G T V : ℕ → ℕ}
    {U : ℕ}

theorem requirements_bound {α : Type} {F : Family α} {I J L B Z C : α → ℕ}
    (hi : Within F I) (hj : Within F J) (hl : Within F L)
    (hb : Within F B) (hz : Within F Z) (hc : Within F C) :
    Within F (fun x => requirements (I x) (J x) (L x) (B x) (Z x) (C x)) := by
  have hp := hi.add (.const 1)
  have hn := (hp.add (.const 1)).pow (hp.add (.const 1))
  have ho := hn.add (((hp.add hi).add hj).mul hn)
  have ht := (Within.const (B:=F) 100).add hn
  have h₁ := ((ht.add ho).add (hp.mul ((Within.const 1).mul hl))).add (hp.mul (hb.mul hl))
  have h₂ := (h₁.add (hn.mul hz)).add ((hp.mul hz).add (hp.mul hz))
  have hv := hp.frame_size (hz.mul hl)
  have h₃ := (h₂.add (hp.mul (hp.mul (hv.mul hl)))).add hv
  have hex := hp.mul (hp.mul hl)
  have h₄ := (h₃.add ((Within.const 1).add ((Within.const 2).mul hp))).add
    (((Within.const 2).mul hex).add (.const 2))
  have he := (hp.tree_cost hp ((hp.mul ((Within.const 1).mul hb)).add (.const 1))).add (.const 1)
  have hcmp := (((hp.tree_cost (.const 1) hb).mul hp).add (.const 3)).mul he
  have hk := hp.price_constant hl (S:=fun x => mock (Z x) (C x)) hz hc
  exact ((h₄.add hcmp).add ((hk.mul (hex.add (.const 1))).add (.const 1))).add
    (((Within.const 4).mul hk).add (.const 3))

def Controls (a : ℕ) :=
  ∀ x i j L B z c, i ≤ x → j ≤ x → L ≤ x → B ≤ x → z ≤ x → c ≤ x →
    Checks i j L B z c (elementary a x)

theorem controls : ∃ a, Controls a := by
  let α := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  let s : α → ℕ := fun v => v.1
  let f (g : α → ℕ) := fun v => min (g v) (s v)
  have he (g : α → ℕ) : Within (elementaryFamily s) (f g) :=
    (elementary_start s).lower (fun _ => min_le_right ..)
  obtain ⟨a,ha⟩ := requirements_bound (he fun v => v.2.1) (he fun v => v.2.2.1)
    (he fun v => v.2.2.2.1) (he fun v => v.2.2.2.2.1) (he fun v => v.2.2.2.2.2.1)
    (he fun v => v.2.2.2.2.2.2)
  refine ⟨a,?_⟩
  intro x i j L B z c hi hj hl hb hz hc
  apply Checks.make
  simpa only [s,f,min_eq_left hi,min_eq_left hj,min_eq_left hl,min_eq_left hb,min_eq_left hz,
    min_eq_left hc] using ha (x,i,j,L,B,z,c)

theorem Controls.apply (h : Controls a) (hf : Enough a f) (hi : i ≤ x) (hj : j ≤ x)
    (hl : L ≤ x) (hb : B ≤ x) (hz : z ≤ x) (hc : c ≤ x) :
    Checks i j L B z c (f x) := by
  have h₀ := h x i j L B z c hi hj hl hb hz hc
  have hm := hf.step x
  exact ⟨h₀.large.trans hm,h₀.count.trans hm,h₀.rows.trans hm,h₀.copy.trans hm,
    h₀.equations.trans hm,h₀.peaks.trans hm,h₀.old.trans hm,h₀.new.trans hm,h₀.space.trans hm,
    h₀.width.trans hm,h₀.expense.trans hm,h₀.compare.trans hm,h₀.rate.trans hm,h₀.charge.trans hm⟩

end CI

end VASS.Ordinary.Travel.Pricing
