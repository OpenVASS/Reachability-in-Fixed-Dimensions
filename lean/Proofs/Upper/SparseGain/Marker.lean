import Proofs.Upper.SparseGain.Inequalities

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J] {M δ : ℕ} {A : J → I → ℤ}

def marginRow (A : J → I → ℤ) (i : I) : Option J → ℤ
  | none => -1
  | some j => A j i

omit [Fintype I] in
theorem read_margin (A : J → I → ℤ) (u : Option J → ℕ) (i : I) :
    read (marginRow A i) u = read (fun j => A j i) (fun j => u (some j)) - u none := by
  simp [read,Fintype.sum_option,marginRow,sub_eq_add_neg,add_comm]

theorem support_without_marker {u : Option J → ℕ} (hu : 0 < u none) :
    (support (fun j => u (some j))).card < (support u).card := by
  classical
  let s := support fun j => u (some j)
  have hs : s.image some ⊂ support u := by
    constructor
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      simpa [s] using hj
    · intro he
      have hi := he ((mem_support _).mpr hu)
      simp at hi
  have hh := Finset.card_lt_card hs
  rw [Finset.card_image_of_injective _ (show Function.Injective (@some J) from fun _ _ h => Option.some.inj h)] at hh
  exact hh

theorem sparse_gain {x : J → ℕ} (ha : Fits M A) (hx : Gains A x) :
    ∃ y, Gains A y ∧ (support y).card ≤ Fintype.card I ∧
      (∑ j, y j) ≤ gainCount (Fintype.card I) M := by
  let z : Option J → ℕ := fun a => a.elim 1 x
  have hf : Fits (M+1) (marginRow A) := by
    rintro i (_|j)
    · exact Nat.succ_pos _
    · exact Nat.le_succ_of_le (ha j i)
  have hz (i : I) : 0 ≤ read (marginRow A i) z := by
    rw [read_margin]
    change 0 ≤ read (fun j => A j i) x - 1
    exact sub_nonneg.mpr (hx i)
  obtain ⟨u,hu,hp,hb,hs⟩ := sparse_inequalities (entry_minors _ _ hf) z hz none (by exact Nat.zero_lt_one)
  let y (j : J) := u (some j)
  have hc : (support y).card ≤ Fintype.card I :=
    Nat.le_of_lt_succ ((support_without_marker hp).trans_le hs)
  refine ⟨y,fun i => ?_,hc,?_⟩
  · have hi := hu i
    rw [read_margin,sub_nonneg] at hi
    exact (show (0 : ℤ) < u none by exact_mod_cast hp).trans_le hi
  · have he : (support y).sum y = ∑ j, y j :=
      Finset.sum_filter_of_ne fun j _ h => Nat.pos_of_ne_zero h
    rw [← he]
    exact ((support y).sum_le_card_nsmul y _ (fun j _ => hb (some j))).trans
      (Nat.mul_le_mul_right _ hc)

theorem polynomial_alternative : PolynomialAlternative := by
  intro I J _ _ A M h
  by_cases hz : ∃ y, Obstructs A y
  · obtain ⟨y,hy⟩ := hz
    exact .inr (obstruction_bound hy h)
  obtain ⟨x,hx⟩ := (gain_alternative A).mpr hz
  exact .inl (sparse_gain h hx)

end VASS.Linear
