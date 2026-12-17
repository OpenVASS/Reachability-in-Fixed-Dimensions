import Statements.ReleaseAccess
import Proofs.Upper.ReleaseCuts.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}
variable {F U S : Finset (Fin d)} {D T K : ℕ} {y : Row d} {e : Arc d}
variable {P : Portion d} {ps : List (Portion d)}
variable {R : ℕ} {head tail : List (Portion d)}

@[simp] theorem inserted_nil : inserted D T ([] : List (Portion d)) = [] := rfl

@[simp] theorem inserted_cons :
    inserted D T (P::ps) = P.insert D T ++ inserted D T ps := rfl

namespace Portion.Valid

theorem insert_walk (hp : P.Valid G B) (D T : ℕ) :
    Walk G P.start (P.insert D T) P.finish :=
  hp.walk.append (hp.loop.copies _)

theorem insert_legal (hp : P.Valid G B) (D T : ℕ) :
    Legal P.guard P.old (P.insert D T) := by
  refine hp.legal.append (hp.safe.copies ?_ _)
  intro i hi
  by_cases hk : i ∈ P.keep
  · exact (hp.flat i hk).ge
  exact (hp.gain i (Finset.mem_sdiff.mpr ⟨hi,hk⟩)).le

theorem preserve (hp : P.Valid G B) (D T : ℕ) (hi : i ∈ P.keep) :
    effect (P.insert D T) i = effect P.word i := by
  rw [Portion.insert,effect_append,effect_copies,hp.flat _ hi,mul_zero,add_zero]

theorem raises (hp : P.Valid G B) (hD : 0 < D) (T : ℕ) (hi : i ∈ P.guard \ P.keep) :
    Reaches P.old (P.insert D T) i T := by
  refine ⟨_,[],(List.append_nil _).symm,?_⟩
  rw [Portion.insert,effect_append,← add_assoc,effect_copies]
  have h : (T : ℤ) ≤ (↑(D*T) : ℤ) :=
    Int.ofNat_le.mpr (Nat.le_mul_of_pos_left T hD)
  apply (h.trans (le_mul_of_one_le_right (Int.natCast_nonneg _)
    (show 1 ≤ effect P.pump i by have := hp.gain i hi;omega))).trans
  exact le_add_of_nonneg_left (hp.legal.finish _ (Finset.mem_sdiff.mp hi).1)

theorem follow (hp : P.Valid G B) (hD : 0 < D) (hi : i ∈ P.guard)
    (hn : ¬Reaches P.old (P.insert D T ++ u) i T) :
    i ∈ P.keep ∧ ¬Reaches P.old P.word i T ∧ ¬Reaches P.exit u i T ∧
    P.old i + effect (P.insert D T ++ u) i = P.exit i + effect u i := by
  have hk : i ∈ P.keep := by
    by_contra h
    exact hn ((hp.raises hD T (Finset.mem_sdiff.mpr ⟨hi,h⟩)).early _)
  have he : (P.old + effect (P.insert D T)) i = P.exit i := by
    rw [Pi.add_apply,hp.preserve D T hk];rfl
  refine ⟨hk,fun h => hn ((h.early _).early _),?_,?_⟩
  · rintro ⟨a,b,h,h₁⟩
    exact hn (Reaches.join ⟨a,b,h,he.symm ▸ h₁⟩)
  · rw [effect_append,← add_assoc,← he];rfl

end Portion.Valid
end VASS.Ordinary.Raw.Terminal
