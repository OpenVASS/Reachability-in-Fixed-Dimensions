import Proofs.Upper.LetterBands.Basic
import Proofs.Upper.LetterCut.Theorem

/-! Every overrun pays for the two preceding pieces, including
the isolated movement at which the budget was exceeded. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P K E a b : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {i : Fin d} {x y z : Stock d}
    {p q r t u v w : List (Stock d)} {I : Letter d P} {C : Visit d P} {B : ℝ}

open Outer

variable {n F j : ℕ} {U : ℝ}


namespace LetterBands

def Rule (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (K E : ℕ) (B : ℝ) (P : ℕ) :=
  ∀ (C : Visit d P) x, C.Valid G A → Ledger.Paid T x C.moves →
    travel T C.moves ≤ B → Alternatives G A T C x K E B

theorem small (h : Rule G A T K E B P) (hc : (Visit.mk a b I p).Valid G A)
    (hp : PoolAt G A (Visit.mk a b I p)) (hx : Ledger.Paid T x p) (hm : travel T p ≤ B) :
    ∃ n ≤ 1, LetterBands G A T I K E B a b x p n := by
  by_cases h₀ : p = []
  · subst p
    exact ⟨0,by decide,.nil hc.order⟩
  refine ⟨1,le_rfl,?_⟩
  have he := LetterBands.cons h₀ hc hp hx
    (.inr ⟨hm,h _ x hc hx hm⟩) (LetterBands.nil (b := b) le_rfl)
  simpa only [List.append_nil] using he

theorem prepend (h : Rule G A T K E B P) (hc : (Visit.mk a b I (u++v)).Valid G A)
    (hp : PoolAt G A (Visit.mk a b I (u++v))) (hx : Ledger.Paid T x (u++v))
    (hm : travel T u ≤ B)
    (ht : ∀ j, (Visit.mk j b I v).Valid G A → PoolAt G A (Visit.mk j b I v) →
      Ledger.Paid T (x+u.sum) v → ∃ n ≤ F, LetterBands G A T I K E B j b (x+u.sum) v n) :
    ∃ n ≤ F+1, LetterBands G A T I K E B a b x (u++v) n := by
  by_cases h₀ : u = []
  · subst u
    simp only [List.nil_append,List.sum_nil,add_zero] at *
    obtain ⟨n,hn,he⟩ := ht a hc hp hx
    exact ⟨n,by omega,he⟩
  obtain ⟨j,h₁,h₂,h₃,h₄⟩ := split hc hp
  obtain ⟨n,hn,he⟩ := ht j h₃ h₄ hx.last
  exact ⟨n+1,by omega,.cons h₀ h₁ h₂ hx.first (.inr ⟨hm,h _ x h₁ hx.first hm⟩) he⟩

theorem count (h : Rule G A T K E B P) (hB : 0 ≤ B)
    (hc : (Visit.mk a b I p).Valid G A) (hp : PoolAt G A (Visit.mk a b I p))
    (hx : Ledger.Paid T x p) (ht : travel T p ≤ F*B) :
    ∃ n ≤ 2*F+1, LetterBands G A T I K E B a b x p n := by
  induction F generalizing a x p with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at ht
    exact small h hc hp hx (ht.trans hB)
  | succ F ih =>
    by_cases hm : travel T p ≤ B
    · obtain ⟨n,hn,he⟩ := small h hc hp hx hm
      exact ⟨n,by omega,he⟩
    obtain ⟨u,z,q,rfl,hu,hz⟩ := pivot (K := 1) hB (by simpa using lt_of_not_ge hm :
      B < 1 * travel T p)
    rw [one_mul] at hu hz
    rw [show u++z::q = (u++[z])++q by simp,travel_append,Nat.cast_succ] at ht
    have hq : travel T q ≤ F*B := by linarith only [hz,ht]
    rw [show 2*(F+1)+1 = (2*F+1+1)+1 by omega]
    apply prepend h hc hp hx hu
    intro j hc' hp' hx'
    obtain ⟨k,h₁,h₂,h₃,h₄⟩ := split (u := [z]) (v := q) hc' hp'
    have hx'' : Ledger.Paid T (x+u.sum) ([z]++q) := hx'
    obtain ⟨n,hn,he⟩ := ih h₃ h₄ hx''.last hq
    exact ⟨n+1,by omega,.cons (p := [z]) (by simp) h₁ h₂ hx''.first (.inl rfl) he⟩

end LetterBands

theorem divide_letter : DivideLetter := by
  obtain ⟨c,h⟩ := letter_cut
  refine ⟨c,?_⟩
  intro d P K F G A T C x B E hc hp hphys hx hB ht
  have hr : LetterBands.Rule G A T K E B P := by
    intro D y hv hy hm R hs
    rcases LetterBands.dichotomy (x := y) hs hm with hf | hf
    · exact .inl hf
    exact .inr ⟨hf,fun hn => h G A T R D y (2*B) hs hv hphys hn hy hf⟩
  exact LetterBands.count hr hB hc hp hx ht

end VASS.Ordinary.Raw.Terminal.Retain
