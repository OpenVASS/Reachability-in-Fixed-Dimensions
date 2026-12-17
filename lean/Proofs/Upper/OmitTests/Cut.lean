import Proofs.Upper.OmitTests.Safe

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {A B H : ℝ} {F : ℕ}

/-- Stop just before the first simultaneous movement that exceeds
the remaining budget. With the pivot included the piece pays for
one full budget, independent of the number of simultaneous changes. -/
theorem pivot {K : ℝ} (hA : 0 ≤ A) (hv : A < K * travel T p) :
    ∃ u v q, p = u++v::q ∧ K * travel T u ≤ A ∧ A < K * travel T (u++[v]) := by
  induction p generalizing A with
  | nil => simp only [travel_nil,mul_zero] at hv; exact (not_lt_of_ge hA hv).elim
  | cons x p ih =>
    rw [travel_cons,mul_add] at hv
    by_cases h : A < K * travel T [x]
    · exact ⟨[],x,p,rfl,by simpa using hA,h⟩
    have he := sub_nonneg.mpr (le_of_not_gt h)
    obtain ⟨u,v,q,rfl,h₁,h₂⟩ := ih he (by linarith)
    refine ⟨x::u,v,q,rfl,?_,?_⟩
    · rw [travel_cons,mul_add]
      linarith only [h₁]
    rw [List.cons_append,travel_cons,mul_add]
    linarith only [h₂]

theorem Eases.pivot (hn : T.Nonempty) (hp : Paid T x (u++v::q))
    (hu : T.card * travel T u ≤ mass T x) (ht : Eases T (x+(u++[v]).sum) q n) :
    ∃ k ≤ n+2, Eases T x (u++v::q) k := by
  have hb := hp.last
  have h' : Paid T (x+u.sum) [v] := Paid.first (q := q) hb
  have he : (∅ : Finset (Fin d)) ⊂ T := Finset.empty_ssubset.mpr hn
  rw [List.sum_append,← add_assoc] at ht
  have hc : Eases T (x+u.sum) (v::q) (n+1) :=
    .cons (p := [v]) (by simp) he (by simpa using h'.isolated) (h'.sub he.1) ht
  exact hc.prepend hp.first (small_omit hn hu)

end VASS.Linear.Ledger
