import Proofs.Upper.ConstantPrice.Shrink

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k : ℕ} {I J K O : Type}
  {S : Setup} {t : K → Term d I J} {F U : K → Frame I}
  {c : K → Finset O} {T : K → O → I → ℤ} {ρ q : O → ℝ} {x : K → ℝ}
  {θ b : ℝ} {a : K} {w : List (Arc d)}

variable [Fintype I]

def generators (U : K → Frame I) (T : K → O → I → ℤ) (j : K × I) :=
  applyInt (T j.1) ((U j.1).gen j.2)

theorem generators_fit (hn : Fintype.card I ≤ p)
    (ht : ∀ a, Supported (T a) (c a)) (hu : ∀ a, (U a).Valid B) :
    Fits (p*(1*B)) (generators U T) :=
  fun j i => dot_bound hn ((ht _).fits i) ((hu _).generators j.2)

theorem generators_outside (ht : ∀ a, Supported (T a) (c a)) (U : K → Frame I)
    (j : K × I) (i : O) (hi : i ∉ c j.1) : generators U T j i = 0 := by
  simp [generators,applyInt,dot,(ht _).outside i hi]

variable [Fintype O] [Fintype K]

theorem shared_price (hn : Fintype.card I ≤ p) (hc : Tree.Shape p c p ∅ univ)
    (ht : ∀ a, Supported (T a) (c a)) (hf : ∀ a, (F a).Valid B)
    (ha : ∀ a, Agree (t a) (F a) (T a) ρ)
    (hu : ∀ a, Shrink (t a) (F a) (U a) (S.removal*L) (nextSpace p L S)
      (Shorten.threshold S.coeff*θ)) (hθ : 0 ≤ θ) :
    ∃ q, (∀ a, Agree (t a) (U a) (T a) q) ∧ ∀ i, |q i| ≤ constant p L S * θ := by
  have ht' := generators_fit (U:=U) hn ht (fun a => (hu a).valid)
  have hs := hc.pull (Prod.fst (β:=I)) univ (fun _ _ => mem_univ _)
    (g:=fun j => c j.1) (fun _ _ => Subset.rfl)
  have he (a) := (ha a).smaller (hf a) (hu a).smaller
  have hb (j) : |evaluate (generators U T j) ρ| ≤ Shorten.threshold S.coeff*θ := by
    rw [generators,← he j.1 j.2]
    exact (hu _).cheap _
  obtain ⟨q,hq,hm⟩ := Tree.symmetric hs ht' (generators_outside ht U)
    (mul_nonneg (Nat.cast_nonneg _) hθ) hb
  refine ⟨q,fun a i => (he a i).trans (hq (a,i)).symm,fun i => (hm i).trans ?_⟩
  rw [← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))) hθ

end VASS.Ordinary.Travel.Pricing
