import Proofs.Upper.ReleaseAccess.Copies

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}
variable {F U S : Finset (Fin d)} {D T K : ℕ} {y : Row d} {e : Arc d}
variable {P : Portion d} {ps : List (Portion d)}
variable {R : ℕ} {head tail : List (Portion d)}

namespace Portions

variable (hp : Portions G B p q x w W U ps)

include hp

theorem walk (D T : ℕ) : Walk G p (inserted D T ps) q := by
  induction hp with
  | nil => exact .nil _
  | cons h _ ih => exact (h.insert_walk ..).append ih

theorem residue (D T : ℕ) (i : Fin d) :
    (D : ℤ) ∣ effect (inserted D T ps) i - effect w i := by
  induction hp with
  | nil => simp
  | @cons P ps q w U h _ ih =>
    rw [inserted_cons,Portion.insert,effect_append,effect_append,effect_append,effect_copies,
      Nat.cast_mul]
    obtain ⟨c,hc⟩ := ih
    exact ⟨T * effect P.pump i + c,by rw [mul_add (D : ℤ),← hc];ring⟩

theorem unchanged (D T : ℕ) (hi : i ∈ U) :
    effect (inserted D T ps) i = effect w i := by
  induction hp with
  | nil => rfl
  | cons h ht ih =>
    rw [inserted_cons,effect_append,effect_append,h.preserve _ _ (ht.inside hi),ih hi]

theorem unhit (hD : 0 < D) (hi : i ∈ W) (hn : ¬Reaches x (inserted D T ps) i T) :
    i ∈ U ∧ ¬Reaches x w i T := by
  induction hp with
  | nil => exact ⟨hi,hn⟩
  | cons h _ ih =>
    obtain ⟨hk,h₁,h₂,_⟩ := h.follow hD hi hn
    obtain ⟨hi',ht⟩ := ih hk h₂
    exact ⟨hi',fun hu => ht (hu.later h₁)⟩

theorem nonnegative (hD : 0 < D) (hx : ∀ i ∈ W, 0 ≤ x i)
    (he : inserted D T ps = u ++ v) (hi : i ∈ W) (hn : ¬Reaches x u i T) :
    0 ≤ x i + effect u i := by
  induction hp generalizing u v with
  | nil =>
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp he.symm
    simpa using hx _ hi
  | cons h _ ih =>
    rw [inserted_cons] at he
    rcases List.append_eq_append_iff.mp he with ⟨c,rfl,hc⟩|⟨c,hc,_⟩
    · obtain ⟨hk,_,ht,he'⟩ := h.follow hD hi hn
      rw [he']
      exact ih (fun j hj => h.legal.finish _ (h.subset hj)) hc hk ht
    · exact h.insert_legal _ _ u _ hc i hi

theorem cut (hD : 0 < D) (he : ps = head ++ P::tail)
    (hi : i ∈ W) (hn : ¬Reaches x (inserted D T head ++ u) i T) :
    i ∈ P.guard ∧ x i + effect (inserted D T head ++ u) i = P.old i + effect u i := by
  induction hp generalizing head with
  | nil => simp at he
  | cons h _ ih =>
    cases head with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨hi,rfl⟩
    | cons Q head =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      rw [inserted_cons,List.append_assoc] at hn ⊢
      obtain ⟨hk,_,ht,he'⟩ := h.follow hD hi hn
      rw [he']
      exact ih he hk ht

end Portions
end VASS.Ordinary.Raw.Terminal
