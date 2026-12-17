import Proofs.Upper.Axial.Project

/-! Two eliminations leave a common integer direction. The positive
scale and both coefficient rows are bounded before choosing any
port values or margins. -/

namespace VASS.Ordinary.Raw.Axis

open Linear Linear.Grouping Linear.Ordered
variable {d L M N B D E R p q : ℕ}
    {G H w u v : List (Arc d)} {i j k l : Fin d}
    {π : Raw.Price d} {a b x y z f : Row d} {A : Axis d}

open Bounds

theorem Valid.mono (h : A.Valid G π i B) (hb : B ≤ D) :
    A.Valid G π i D :=
  ⟨h.pos,h.size.trans hb,fun j => (h.stride j).trans hb,fun j => (h.fee j).trans hb,
    fun c hc j => (h.simple c hc j).trans hb,h.along,h.parallel⟩

theorem small_limit : ∃ c, ∀ L, limit L ≤ elementary c L := by
  have h := elementary_start (id : ℕ → ℕ)
  have h₂ := h.mul h
  have ht : Within (elementaryFamily id) rawSize := h.mul (h.mul h₂)
  have hx := ht.mul h₂
  have hb : Within (elementaryFamily id) firstSize := hx.add hx
  have he := hb.mul h₂
  have hc : Within (elementaryFamily id) coeff := (ht.mul hb).add (he.add he)
  have hm := hc.mul h₂
  exact hc.add ((hm.add hm).add (hc.mul ht))

theorem make (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hg : cycleRank G ≤ 3) (hp : π.Proper G) (hf : π.Small L) (hi : BothSigns G i) :
    ∃ A : Axis d, A.Valid G π i (limit L) := by
  obtain ⟨a,b,ha,ha',hb,hb',h₁,h₂,h₃⟩ := choose hd hl hv hi hp hf
  let A := project π.row i a b
  obtain ⟨hm,hs,he⟩ := coefficients h₁ h₂ h₃ i
  have h₄ : coeff L ≤ limit L := Nat.le_add_right ..
  refine ⟨A,?_,hm.trans h₄,fun j => (hs j).trans h₄,fun j => (he j).trans h₄,?_,?_,?_⟩
  · have := mul_pos ha' hb'
    change 0 < (pairing π.row a * b i).toNat
    omega
  · intro c hc j
    exact small_part hm hs he (hc.size hl hv) (cost_small hd hl hv hf.1 hc) _ _
  · intro z hz
    exact mem_slice.mp (projected ha ha' hb hb' hz)
  · intro x y hx hy
    exact collinear (dimension_le hg hp hb hb')
      (projected ha ha' hb hb' hx) (projected ha ha' hb hb' hy)

end VASS.Ordinary.Raw.Axis

namespace VASS.Ordinary.Raw

theorem axis_rule : AxisRule := by
  obtain ⟨c,hc⟩ := Axis.small_limit
  refine ⟨c,?_⟩
  intro d G π i L hd hl hv hg hp hf hi
  obtain ⟨_,h⟩ := Axis.make hd hl hv hg hp hf hi
  exact ⟨_,h.mono (hc L)⟩

end VASS.Ordinary.Raw
