import Statements.Minors

/-! Choose a largest nonzero square minor using only columns from
a prescribed set. A dependence on that set forces a missed column. -/

namespace VASS.Linear

variable {I J : Type} {A : J → I → ℤ} {n : ℕ} {r : Fin n → J} {c : Fin n → I}

@[simp] theorem square_apply (A : J → I → ℤ) (r : Fin n → J) (c : Fin n → I)
    (j k : Fin n) : square A r c j k = A (r j) (c k) := rfl

theorem square_cols (h : (square A r c).det ≠ 0) : Function.Injective c := by
  intro i j e
  by_contra hn
  exact h (Matrix.det_zero_of_column_eq hn (fun k => by simp only [square_apply,e]))

theorem square_rows (h : (square A r c).det ≠ 0) : Function.Injective r := by
  intro i j e
  by_contra hn
  exact h (Matrix.det_zero_of_row_eq hn (funext fun k => by simp only [square_apply,e]))

namespace Minor

def Has (A : J → I → ℤ) (S : I → Prop) (n : ℕ) :=
  ∃ (r : Fin n → J) (c : Fin n → I), (∀ k, S (c k)) ∧ (square A r c).det ≠ 0

theorem maximum [Fintype I] (A : J → I → ℤ) (S : I → Prop) :
    ∃ n, Has A S n ∧ ∀ m, Has A S m → m ≤ n := by
  classical
  have he : Has A S 0 := ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by rw [Matrix.det_isEmpty]; decide⟩
  refine ⟨_,Nat.findGreatest_spec (Nat.zero_le (Fintype.card I)) he,fun m h => ?_⟩
  apply Nat.le_findGreatest _ h
  obtain ⟨r,c,_,hc⟩ := h
  simpa using Fintype.card_le_of_injective c (square_cols hc)

theorem sum_image [Fintype I] (c : Fin n → I) (hi : Function.Injective c)
    (f : I → ℤ) (he : ∀ i, (∀ k, c k ≠ i) → f i = 0) :
    ∑ k, f (c k) = ∑ i, f i := by
  exact Finset.sum_of_injOn (s := Finset.univ) (t := Finset.univ) (g := f) c hi.injOn (fun k _ => Finset.mem_univ (c k))
    (fun i _ h => he i fun k e => h ⟨k,Finset.mem_univ k,e⟩) (fun _ _ => rfl)

theorem independent {R : Type} [CommRing R] [IsDomain R]
    {M : Matrix (Fin n) (Fin n) R} (h : M.det ≠ 0)
    (v : Fin n → R) (he : ∀ j, ∑ k, v k * M j k = 0) : ∀ i, v i = 0 := by
  refine (Fintype.linearIndependent_iff (v := M.col) (R := R)).mp
    (Matrix.linearIndependent_cols_of_det_ne_zero h) v ?_
  funext j
  rw [Finset.sum_apply]
  exact he j

theorem missed [Fintype I] (h : (square A r c).det ≠ 0)
    {x : I → ℕ} (hx : Kernel A x) (hp : ∃ i, 0 < x i) :
    ∃ i, 0 < x i ∧ ∀ k, c k ≠ i := by
  by_contra! hn
  have he (j : Fin n) : ∑ k, (x (c k) : ℤ) * square A r c j k = 0 := by
    have hz : ∀ i, (∀ k, c k ≠ i) → (x i : ℤ) * A (r j) i = 0 := by
      intro i e
      have hi : x i = 0 := Nat.eq_zero_of_not_pos fun h =>
        (hn i h).elim fun k g => e k g
      simp [hi]
    apply (sum_image c (square_cols h) (fun i => (x i : ℤ)*A (r j) i) hz).trans
    apply Eq.trans _ (hx (r j))
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  obtain ⟨i,hi⟩ := hp
  obtain ⟨k,rfl⟩ := hn i hi
  have hz := independent h (fun k => (x (c k) : ℤ)) he k
  omega

end Minor
end VASS.Linear
