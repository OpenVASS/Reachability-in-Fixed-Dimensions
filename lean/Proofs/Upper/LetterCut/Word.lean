import Proofs.Upper.LetterCut.Rate

/-! A letter with no pure debit can decrease its tested coordinate by
only a bounded amount. Sum those decreases before and after a visit to
bound a positive suffix inside the visit. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P K E a b : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {i : Fin d} {x y z : Stock d}
    {p q r t u v w : List (Stock d)} {I : Letter d P} {C : Visit d P} {B : ℝ}

variable {cs ds us es : List (Visit d P)} {Ω : Finset (Letter d P)}
    {n : ℕ} {U : ℝ} {δ : Stock d}

namespace Polar


theorem Calm.word (h : Calm T R x (moves cs) B) (hr : R ⊆ T) (he : Rate d P E)
    (hc : Visits G A a b cs) (hu : Greedy.Uses Visit.letter Ω cs)
    (hn : ∀ I ∈ Ω, ∀ z, Letter.admits I z → (∀ j ∈ R, z j = 0) → 0 ≤ z i) :
    0 ≤ (moves cs).sum i + cs.length * (E*(2*B)) := by
  induction hc generalizing x with
  | nil => simp [moves]
  | @cons C b cs hC hc ih =>
    rw [moves_cons] at h ⊢
    obtain ⟨v,hv,hz,hb⟩ := h.first.point hr he hC.admits i
    have h₀ := hn _ (hu _ List.mem_cons_self) v hv hz
    have h₁ := ih h.last (fun _ ht => hu _ (List.mem_cons_of_mem _ ht))
    rw [List.sum_append,Pi.add_apply,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [(abs_le.mp hb).1,h₀,h₁]

theorem suffix (h : Calm T R x (moves (us++C::es)) B)
    (hr : R ⊆ T) (he : Rate d P E) (hc : Visits G A a b (us++C::es))
    (hu : Greedy.Uses Visit.letter Ω (us++C::es)) (hU : 0 ≤ U)
    (hi : Polar Ω R i ((moves (us++C::es)).sum i) U)
    (hn : (us++C::es).length ≤ n) (hf : C.moves = u++v) :
    v.sum i ≤ U + n*(E*(2*B)) := by
  obtain ⟨_,hs,ht⟩ := hc.divide
  have hC : C.Valid G A := (hc.mem (List.mem_append_right _ List.mem_cons_self)).2.2
  have hE : Visits G A (C.last+1) b es := by cases ht; assumption
  have hI := hu C (List.mem_append_right _ List.mem_cons_self)
  rw [moves_append,moves_cons,hf] at h
  have hmid := h.last.first
  have hB := h.nonneg hr
  have hbound : 0 ≤ E*(2*B) := by positivity
  rw [List.length_append,List.length_cons] at hn
  rcases hi with hno|⟨hcap,hno⟩
  · have hm : C.letter.admits v.sum := NoGain.subsum hC (by
      rw [hf]
      exact fun _ h => List.mem_append_right _ h)
    obtain ⟨z,hz,hz',hh⟩ := hmid.last.point hr he hm i
    have hl : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hmul := le_mul_of_one_le_left hbound hl
    linarith only [(abs_le.mp hh).2,hno _ hI z hz hz',hmul,hU]
  have hleft := h.first.word hr he hs (fun _ hx => hu _ (List.mem_append_left _ hx)) hno
  have hright := h.last.last.word hr he hE
    (fun _ hx => hu _ (List.mem_append_right _ (List.mem_cons_of_mem _ hx))) hno
  have hm : C.letter.admits u.sum := NoGain.subsum hC (by
    rw [hf]
    exact fun _ h => List.mem_append_left _ h)
  obtain ⟨z,hz,hz',hh⟩ := hmid.first.point hr he hm i
  rw [moves_append,moves_cons,hf] at hcap
  simp only [List.sum_append,Pi.add_apply] at hcap
  have hl : (us.length:ℝ) + (es.length + 1) ≤ n := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_right hl hbound
  linarith only [hcap,hleft,hright,(abs_le.mp hh).1,hno _ hI z hz hz',hmul]

end Polar
end VASS.Ordinary.Raw.Terminal.Retain
