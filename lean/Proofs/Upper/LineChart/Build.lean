import Proofs.Upper.LineChart.Basis

namespace VASS.Ordinary.Raw.Chart

open Linear Linear.Grouping Linear.Ordered
variable {d L M N B D E R p q : ℕ}
    {G H w u v : List (Arc d)} {i j k l : Fin d} {J : Journey d}
    {π : Raw.Price d} {x y z f : Row d} {A : Axis d} {C : Chart d}
    {a b s t : ℤ}

theorem Valid.mono (h : C.Valid G π i j B) (hb : B ≤ D) : C.Valid G π i j D :=
  ⟨h.pos,h.along,h.free,h.fixed,fun l => (h.small l).trans hb,
    fun l => (h.stride l).trans hb,fun l => (h.fee l).trans hb,h.equation⟩

theorem build (h : A.Valid G π i B) (hs : A.Support G π i j) :
    ∃ C : Chart d, C.Valid G π i j (B*(B*B)+B*(B*B)) := by
  obtain ⟨y,hy,hj,hb,he⟩ := orient h hs
  let C := fromRow A j y
  have hl : liftRow C.direction = (A.scale : ℝ) • liftRow y := by
    ext
    simp [C,fromRow,liftRow]
  have hm : liftRow C.direction ∈ Axis.slice G π.row i := by
    rw [hl]
    exact Submodule.smul_mem _ _ hy
  obtain ⟨h₁,h₂,h₃⟩ := Axis.mem_slice.mp hm
  have aux (f : Row d) (hf : ∀ l, (f l).natAbs ≤ B) (l : Fin d) :
      (f l * y j - f j * y l).natAbs ≤ B*(B*B)+B*(B*B) := by
    apply (Int.natAbs_sub_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hf _) (hb _)) (Nat.mul_le_mul (hf _) (hb _))
  refine ⟨C,?_,h₁,h₂,h₃,?_,aux _ h.stride,aux _ h.fee,
    fun _ hx l => equation (he _ hx l)⟩
  · exact mul_pos (by exact_mod_cast h.pos : (0 : ℤ) < A.scale) hj
  · intro l
    change ((A.scale : ℤ)*y l).natAbs ≤ _
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul h.size (hb _)).trans (Nat.le_add_right ..)

theorem Valid.closed (h : C.Valid G π i j B) (hw : Walk G p w p) (l : Fin d) :
    C.direction j * effect w l = C.direction l * effect w j +
      C.stride l * effect w i + C.fee l * cost π.row w :=
  h.equation _ (closed_space hw) l

theorem Valid.unique (h : C.Valid G π i j B) (hu : Walk G p u q) (hv : Walk G p v q)
    (hr : ReachControl G q p) (hi : effect u i = effect v i)
    (hj : effect u j = effect v j) (hc : cost π.row u = cost π.row v) :
    effect u = effect v := by
  obtain ⟨w,hw⟩ := hr
  funext l
  have he : C.direction j * effect (u++w) l = C.direction j * effect (v++w) l := by
    rw [h.closed (hu.append hw),h.closed (hv.append hw)]
    simp only [effect_append,cost_append,hi,hj,hc]
  have := mul_left_cancel₀ h.pos.ne' he
  rwa [effect_append,effect_append,add_left_inj] at this

end VASS.Ordinary.Raw.Chart

namespace VASS.Ordinary.Raw

theorem chart_rule : ChartRule := fun _ _ _ _ _ _ => Chart.build

theorem chart_unique : ChartUnique := by
  intro d C G π i j B h p q u v
  exact h.unique

end VASS.Ordinary.Raw
