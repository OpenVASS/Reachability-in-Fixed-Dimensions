import Proofs.Upper.Equations.Kernel

namespace VASS.Linear.Grouping.Equations
open Minor

variable {I : Type} {d h M : ℕ} {A : I → Price d}
    {r : Fin h → I} {c : Fin h → Fin d}

variable {K : Type} [Field K] [CharZero K]

theorem projection (hn : (square A r c).det ≠ 0) (x : Fin d → K) :
    ∃ y ∈ spanOver K (A ∘ r), ∀ k, y (c k) = x (c k) := by
  let P := (Int.castRingHom K).mapMatrix (square A r c)
  have hu : IsUnit P.det := by
    unfold P;rw [← RingHom.map_det]
    apply isUnit_iff_ne_zero.mpr
    change ((square A r c).det : K) ≠ 0
    exact_mod_cast hn
  let u := Matrix.vecMul (x ∘ c) P⁻¹
  have hmul : Matrix.vecMul u P = x ∘ c := by
    unfold u
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul P hu,Matrix.vecMul_one]
  let w (l : Fin h) (i : Fin d) := (A (r l) i : K)
  have hw (l) : w l ∈ spanOver K (A ∘ r) := Submodule.subset_span ⟨l,rfl⟩
  refine ⟨∑ l, u l • w l,(spanOver K (A ∘ r)).sum_mem
      (fun l _ => (spanOver K (A ∘ r)).smul_mem _ (hw l)),fun k => ?_⟩
  rw [Finset.sum_apply]
  exact congrFun hmul k

omit [CharZero K] in
theorem span_le : spanOver K (A ∘ r) ≤ spanOver K A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Submodule.subset_span ⟨r j,rfl⟩

theorem solve (hn : (square A r c).det ≠ 0)
    (hm : ∀ m, Has A (fun _ => True) m → m ≤ h) (x : Fin d → K)
    (hx : ∀ i, value (rows A r c i) x = 0) : x ∈ spanOver K (A ∘ r) := by
  obtain ⟨y,hy,he⟩ := projection hn x
  have hz : ∀ i, value (rows A r c i) (x-y) = 0 := by
    intro i
    rw [value_sub,hx i,vanishes hn hm (span_le hy),sub_self]
  have h₀ := zero_of_projection hn (x-y) hz (fun k => by rw [Pi.sub_apply,he k,sub_self])
  rw [sub_eq_zero.mp h₀];exact hy

theorem characterize (hn : (square A r c).det ≠ 0)
    (hm : ∀ m, Has A (fun _ => True) m → m ≤ h) (x : Fin d → K) :
    x ∈ spanOver K A ↔ ∀ i, value (rows A r c i) x = 0 :=
  ⟨fun hx => vanishes hn hm hx,fun hx => span_le (solve hn hm x hx)⟩

end VASS.Linear.Grouping.Equations
