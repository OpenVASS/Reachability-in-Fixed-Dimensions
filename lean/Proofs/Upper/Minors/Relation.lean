import Proofs.Upper.Minors.Expansion
import Proofs.Upper.Minors.Maximum

/-! Signed dependencies with the exact minor bound, on at most
one more column than the largest nonsingular submatrix on the support. -/

namespace VASS.Linear

namespace Minor

variable {I J : Type} {n : ℕ} {δ : ℕ} {A : J → I → ℤ}

def place [DecidableEq I] (c : Fin n → I) (v : Fin n → ℤ) (i : I) :=
  ∑ k, if c k = i then v k else 0

theorem place_at [DecidableEq I] {c : Fin n → I} (h : Function.Injective c)
    (v : Fin n → ℤ) (k : Fin n) : place c v (c k) = v k := by
  simp [place,h.eq_iff]

theorem place_off [DecidableEq I] {c : Fin n → I} {i : I} (h : ∀ k, c k ≠ i)
    (v : Fin n → ℤ) : place c v i = 0 := by simp [place,h]

theorem place_bound [DecidableEq I] {c : Fin n → I} (h : Function.Injective c)
    {v : Fin n → ℤ} (hv : ∀ k, (v k).natAbs ≤ δ) (i : I) : (place c v i).natAbs ≤ δ := by
  by_cases he : ∃ k, c k = i
  · obtain ⟨k,rfl⟩ := he
    rw [place_at h]
    exact hv k
  push Not at he
  simp [place_off he]

theorem place_dot [Fintype I] [DecidableEq I] {c : Fin n → I} (h : Function.Injective c)
    (v : Fin n → ℤ) (b : I → ℤ) :
    ∑ i, b i * place c v i = ∑ k, b (c k) * v k := by
  rw [← sum_image c h (fun i => b i * place c v i) (fun _ hi => by simp only [place_off hi,mul_zero])]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (place_at h v k)

theorem supported [Fintype I] (h : MinorBound A δ) {x : I → ℕ} (hx : Kernel A x)
    (hp : ∃ i, 0 < x i) :
    ∃ (n : ℕ) (r : Fin n → J) (c : Fin (n+1) → I) (z : I → ℤ),
      Function.Injective r ∧ Function.Injective c ∧ (∀ k, 0 < x (c k)) ∧
      (∀ j, ∑ i, A j i * z i = 0) ∧ (∀ i, (∀ k, c k ≠ i) → z i = 0) ∧
      (∀ i, (z i).natAbs ≤ δ) ∧ z (c 0) ≠ 0 := by
  classical
  obtain ⟨n,⟨r,v,hv,hn⟩,hm⟩ := maximum A (fun i => 0 < x i)
  obtain ⟨i,hi,he⟩ := missed hn hx hp
  let c := front i v
  have hc : Function.Injective c := front_inj (square_cols hn) he
  have hp' (k) : 0 < x (c k) := by
    cases k using Fin.cases with
    | zero => exact hi
    | succ k => exact hv k
  refine ⟨n,r,c,place c (cof A r c),square_rows hn,hc,hp',?_,fun _ ho => place_off ho _,
    place_bound hc (cof_le h r c),?_⟩
  · intro j
    rw [place_dot hc,expand]
    by_contra hg
    exact (Nat.not_succ_le_self n) (hm _ ⟨front j r,c,hp',hg⟩)
  · rw [place_at hc]
    unfold c
    rw [cof_zero]
    exact hn

end Minor

theorem determinantal_relations : DeterminantalRelations := by
  intro I J _ A δ h x hx hp
  obtain ⟨_,_,c,z,_,_,hc,hz,he,hb,hn⟩ := Minor.supported h hx hp
  refine ⟨z,hz,fun i hi => he i ?_,hb,c 0,hn⟩
  intro k g
  exact (hc k).ne' (g.symm ▸ hi)

end VASS.Linear
