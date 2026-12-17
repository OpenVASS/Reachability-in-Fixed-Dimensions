import Proofs.Upper.Abundance.Steps

namespace VASS.Linear.Margin

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {x : I → ℕ} {A : J → I → ℤ} {M B R t : ℕ}

variable {f : J → ℤ} {α : I ⊕ I → ℕ} {β : I → ℕ}

theorem fixed {K : ℕ} (h : Certificate (changes A x K) demand f α β) (i : I) :
    (∑ j, f j * A j i) = α (.inl i) + (β i : ℤ) := by
  simpa [changes,demand] using h.2 (.inl i)

theorem free {K : ℕ} (h : Certificate (changes A x K) demand f α β) (i : I)
    (hi : K ≤ x i) : (∑ j, f j * A j i) = 0 := by
  have he : -(∑ j, f j * A j i) = (α (.inr i) : ℤ) := by
    simpa [changes,demand,hi,Finset.sum_neg_distrib] using h.2 (.inr i)
  have := fixed h i
  omega

theorem price (h : Certificate (changes A x (t*R)) demand f α β)
    (hf : ∀ j, (f j).natAbs ≤ B) (ha : Fits M A) :
    let c := fun i => ∑ j, f j * A j i
    (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧
    read c x ≤ (t*(Fintype.card I*(Fintype.card J*(B*M)*R)) : ℕ) := by
  intro c
  refine ⟨fun i => ?_,?_,?_⟩
  · unfold c;rw [fixed h];omega
  · obtain ⟨i,hi⟩ := h.1
    exact ⟨i,by unfold c;rw [fixed h];omega⟩
  have hx (i) : (c i * (x i : ℤ)).natAbs ≤ Fintype.card J*(B*M)*(t*R) := by
    by_cases hi : t*R ≤ x i
    · simp [c,free h i hi]
    · rw [Int.natAbs_mul,Int.natAbs_natCast]
      refine Nat.mul_le_mul ?_ (le_of_not_ge hi)
      have e := sum_abs_le (M := B*M) (fun j => f j * A j i) Finset.univ
        (fun j => by rw [Int.natAbs_mul];exact Nat.mul_le_mul (hf j) (ha j i))
      rwa [Finset.card_univ] at e
  have he := sum_abs_le _ Finset.univ hx
  rw [Finset.card_univ] at he
  rw [show t*(Fintype.card I*(Fintype.card J*(B*M)*R)) =
    Fintype.card I*(Fintype.card J*(B*M)*(t*R)) by ring]
  unfold read
  omega

end VASS.Linear.Margin

namespace VASS.Linear

open Margin

theorem margin_alternative : MarginAlternative := by
  classical
  intro I J _ _ A M t x ha B
  let m := Fintype.card I
  let d := Fintype.card J
  let R := box (m+m+m+1) (d+m) (M+1)
  let D := dualSize (m+m) d m (M+1)
  have h := strict_alternative _ _ (M+1) (by omega) (fits ha x (t*R)) (fits_unit (I := I) M)
  simp only [Fintype.card_sum] at h
  have hb : B = R+D+m*(d*(D*M)*R) := rfl
  rcases h with ⟨v,hv,hb'⟩|⟨f,α,β,hf,he,_,_⟩
  · exact .inl (step hv hb' (show R ≤ B by omega))
  · right
    obtain ⟨hn,hp,hc⟩ := price hf he ha
    exact ⟨f,fun j => (he j).trans (show D ≤ B by omega),hn,hp,hc.trans
      (Int.ofNat_le.mpr (Nat.mul_le_mul_left t (show m*(d*(D*M)*R) ≤ B by omega)))⟩

end VASS.Linear
