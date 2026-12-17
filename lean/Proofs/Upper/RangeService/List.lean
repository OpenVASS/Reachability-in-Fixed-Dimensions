import Statements.SupplyStock
import Proofs.Upper.RetainStock.Cuts

/-! The easy pieces of different visits concatenate without a change in the
entering stocks or any extra test at a visit boundary. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d P a b c i j k h B K L N n M : ℕ} {G : List (Arc d)} {C : Chunk d}
  {H : Space d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m u v : List (Stock d)} {T W : Finset (Fin d)} {x y : Stock d} {α β : ℝ}

theorem append_eases (hu : Ledger.Eases T x u n) (hv : Ledger.Eases T (x+u.sum) v k) :
    Ledger.Eases T x (u++v) (n+k) := by
  induction hu with
  | nil =>
    simpa using hv
  | @cons x p q n D hp hd hf ht _ ih =>
    rw [List.append_assoc,Nat.succ_add]
    rw [List.sum_append,← add_assoc] at hv
    exact .cons hp hd hf ht (ih hv)

theorem easy_eases (he : Easy T B x cs) :
    ∃ n ≤ cs.length*B, Ledger.Eases T x (moves cs) n := by
  induction cs generalizing x with
  | nil => exact ⟨0,Nat.zero_le _,.nil _⟩
  | cons D cs ih =>
    have hd : ∃ n ≤ B, Ledger.Eases T x D.moves n := by simpa using he [] D cs rfl
    have ht : Easy T B (x+D.moves.sum) cs := by
      intro us E vs h
      simpa only [moves_cons,List.sum_append,add_assoc] using he (D::us) E vs (by rw [h]; rfl)
    obtain ⟨n,hn,hu⟩ := hd
    obtain ⟨l,hl,hv⟩ := ih ht
    refine ⟨_,?_,append_eases hu hv⟩
    rw [List.length_cons,Nat.succ_mul]
    omega

end VASS.Ordinary.Raw.Terminal.Outer
