import Proofs.Upper.Normals.Integral
import Proofs.Upper.Equations.Projection
import Proofs.Upper.FreshSigns.Rank

/-! A bounded linear section of the restriction to the waiting coordinates. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Shift

open Travel Linear Linear.Ordered Linear.Grouping Linear.Grouping.Equations Linear.Minor

variable {d h M B : ℕ} {I : Type} {A : I → Price d} {r : Fin h → I}
  {c : Fin h → Fin d} {x y : Stock d} {W : Finset (Fin d)} {H : Space d}

def cost (d M B : ℕ) : ℕ := B + d * (minorSize d M * B)

theorem selected_bound (hf : Fits M A) (hn : (square A r c).det ≠ 0)
    (hy : y ∈ spanOver ℝ (A ∘ r)) (hc : ∀ k, |y (c k)| ≤ B) (i : Fin d) :
    |y i| ≤ cost d M B := by
  by_cases hi : ∃ k, c k = i
  · obtain ⟨k,rfl⟩ := hi
    exact (hc k).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hm : ∀ m, Has (A ∘ r) (fun _ => True) m → m ≤ h := by
    rintro m ⟨s,t,_,hs⟩
    simpa using Fintype.card_le_of_injective s (square_rows hs)
  have hn' : (square (A ∘ r) id c).det ≠ 0 := hn
  have he := vanishes hn' hm hy i
  rw [rows,if_neg hi,value_place,Fin.sum_univ_succ,front_zero,cof_zero] at he
  simp only [front_succ] at he
  have hd : h ≤ d := by simpa using Fintype.card_le_of_injective c (square_cols hn)
  have hl := lower_one (z := (square (A ∘ r) id c).det) (by exact_mod_cast hn')
  have hfit : Fits M (A ∘ r) := fun k => hf (r k)
  let v := cof (A ∘ r) id (front i c)
  calc
    |y i| ≤ |((square (A ∘ r) id c).det : ℝ) * y i| := by
      rw [abs_mul];exact le_mul_of_one_le_left (abs_nonneg _) hl
    _ = |∑ k, (v k.succ : ℝ) * y (c k)| := by
      rw [eq_neg_of_add_eq_zero_left he,abs_neg]
    _ ≤ ∑ k, |(v k.succ : ℝ) * y (c k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin h, (minorSize d M : ℝ) * B := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul (lift_bound (cof_le (Equations.bound hfit) id (front i c) k.succ))
        (hc k) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = ((h * (minorSize d M * B) : ℕ) : ℝ) := by
      simp [nsmul_eq_mul]
    _ ≤ cost d M B := Nat.cast_le.mpr
      ((Nat.mul_le_mul_right _ hd).trans (Nat.le_add_left _ _))

def erase (W : Finset (Fin d)) (A : I → Price d) (a : I) : Price d :=
  fun i => if i ∈ W then A a i else 0

theorem masked (W : Finset (Fin d)) (hx : x ∈ spanOver ℝ A) :
    mask W x ∈ spanOver ℝ (erase W A) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨a,?_⟩
    funext i
    by_cases hi : i ∈ W <;> simp [mask_apply,erase,hi]
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add];exact Submodule.add_mem _ a b
  | smul t x _ a => rw [map_smul];exact Submodule.smul_mem _ _ a

theorem lift_section (hf : Fits M A) (hx : x ∈ spanOver ℝ A)
    (hb : ∀ i ∈ W, |x i| ≤ B) :
    ∃ y ∈ spanOver ℝ A, mask W y = mask W x ∧ ∀ i, |y i| ≤ cost d M B := by
  obtain ⟨h,⟨r,c,_,hn⟩,hm⟩ := maximum (erase W A) (fun _ => True)
  have hc (k) : c k ∈ W := by
    by_contra hk
    apply hn
    apply Matrix.det_eq_zero_of_column_eq_zero k
    intro j
    exact if_neg hk
  have hd : (square A r c).det ≠ 0 := by
    have he : square (erase W A) r c = square A r c := by
      ext i j
      exact if_pos (hc j)
    rwa [he] at hn
  obtain ⟨y,hy,he⟩ := projection hd x
  have hy' := span_le hy
  refine ⟨y,hy',?_,selected_bound hf hd hy (fun k => by rw [he];exact hb _ (hc k))⟩
  apply sub_eq_zero.mp
  exact zero_of_projection hn _ (vanishes hn hm
    ((spanOver ℝ (erase W A)).sub_mem (masked W hy') (masked W hx))) (fun k => by
      simp only [Pi.sub_apply,mask_apply,if_pos (hc k),he,sub_self])

theorem section_of_small (hs : SmallSpace H M) (hx : x ∈ H)
    (hb : ∀ i ∈ W, |x i| ≤ B) :
    ∃ y ∈ H, mask W y = mask W x ∧ ∀ i, |y i| ≤ cost d M B := by
  obtain ⟨S,hS,rfl⟩ := hs
  let A : S → Price d := fun a => a.1
  have he : Submodule.span ℝ (liftRow '' S) = spanOver ℝ A := by
    unfold spanOver
    congr 1
    ext v
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a.1,a.2,rfl⟩
  rw [he] at hx ⊢
  exact lift_section (A := A) (fun a => hS a.1 a.2) hx hb

end VASS.Ordinary.Raw.Terminal.Redemption.Shift
