import Proofs.Upper.LetterCut.Word
import Proofs.Upper.LetterCut.Cap

/-! Keep an actual subplan at every visit. The new terminal request on
each omitted site costs at most the net allowance plus the sum of the
individual debit bounds. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P K E a b : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {i : Fin d} {x y z : Stock d}
    {p q r t u v w : List (Stock d)} {I : Letter d P} {C : Visit d P} {B : ℝ}


theorem polar_cut : PolarCut := by
  obtain ⟨c,hc⟩ := Polar.rate
  refine ⟨c,?_⟩
  intro d P K a b n G A T R cs Ω x B U E hr hv hn hu hphys hp hb hU hno us C es he
  subst cs
  have hv' : C.Valid G A := (hv.mem (List.mem_append_right _ List.mem_cons_self)).2.2
  have h₀ : Polar.Calm T R x (moves (us++C::es)) B := ⟨hp,hb⟩
  have hB := h₀.nonneg hr
  have hcap (u v) (huv : C.moves = u++v) (i) (hi : i ∈ T \ R) :
      v.sum i ≤ U + n*(E*(2*B)) :=
    Polar.suffix h₀ hr (hc d P) hv hu hU (hno i hi) hn huv
  rw [moves_append,moves_cons] at h₀
  have hmid := h₀.last.first
  obtain ⟨q,hq,hb',hp',he',ht⟩ := ExitCap.retain hv' hphys hmid.paid hcap
  refine ⟨q,hq,hb',hp',he',ht.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact ExitCap.charge hr (hmid.low _ (List.prefix_refl _)) (by positivity)

end VASS.Ordinary.Raw.Terminal.Retain
