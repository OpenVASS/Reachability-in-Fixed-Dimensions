import Proofs.Upper.OmitTests.Cut

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {A B H : ℝ} {F : ℕ}

theorem ease_count {x : Stock d} {p : List (Stock d)} (hn : T.Nonempty) (ha : 0 ≤ A) (hp : Paid T x p) (hf : Floor T x p A) :
    ∃ n, Eases T x p n ∧ n*A ≤ A + 2*(T.card * travel T p) := by
  by_cases h : T.card * travel T p ≤ A
  · obtain ⟨n,hn',he⟩ := Eases.one hn hp (h.trans hf.start)
    have hn'' : (n : ℝ) ≤ 1 := by exact_mod_cast hn'
    have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) T.card) (travel_nonneg T p)
    exact ⟨n,he,by linarith only [mul_le_mul_of_nonneg_right hn'' ha,ht]⟩
  obtain ⟨u,v,q,rfl,hu,hv⟩ := pivot ha (lt_of_not_ge h)
  have hp' : Paid T x ((u++[v])++q) := by simpa using hp
  have hf' : Floor T x ((u++[v])++q) A := by simpa using hf
  obtain ⟨n,he,hc⟩ := ease_count hn ha hp'.last hf'.last
  obtain ⟨k,hk,hk'⟩ := Eases.pivot hn hp (hu.trans hf.start) he
  have hk'': (k : ℝ) ≤ n+2 := by exact_mod_cast hk
  refine ⟨k,hk',?_⟩
  rw [show u++v::q = (u++[v])++q by simp,travel_append,mul_add]
  linarith only [hv,hc,mul_le_mul_of_nonneg_right hk'' ha]
termination_by p.length
decreasing_by
  subst p
  rw [List.length_append,List.length_cons]
  omega

theorem omit_tests : OmitTests := by
  refine ⟨?_,fun _ _ _ _ _ h hp hq => h.restore hp hq,fun _ _ _ h => h.isolated⟩
  intro d T x p A F hn ha hp hf hv
  rcases ha.eq_or_lt with rfl|h
  · rw [mul_zero] at hv
    have h₀ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) T.card) hv
    obtain ⟨n,hn',he⟩ := Eases.one hn hp (h₀.trans hf.start)
    exact ⟨_,hn'.trans (Nat.succ_pos _),he⟩
  obtain ⟨n,he,hc⟩ := ease_count hn ha hp hf
  have hu := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) T.card)
  have hl : (n : ℝ) ≤ 2*T.card*F+1 := by
    apply le_of_mul_le_mul_right _ h
    linarith only [hu,hc]
  exact ⟨n,by exact_mod_cast hl,he⟩

end VASS.Linear.Ledger
