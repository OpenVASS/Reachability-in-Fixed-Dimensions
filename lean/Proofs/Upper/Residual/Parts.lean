import Statements.Residual
import Proofs.Upper.LowGroups.Theorem

namespace List

variable {α β : Type} {u v w t : List α} {bs cs : List (List α)}

theorem Subperm.remainder (h : u.Subperm v) : ∃ w, (u ++ w).Perm v := by
  obtain ⟨z,hz,hs⟩ := subperm_iff.mp h
  obtain ⟨w,hw⟩ := hs.exists_perm_append
  exact ⟨w,hw.symm.trans hz⟩

theorem Subperm.join (h : u.Subperm v) (g : w.Subperm t) :
    (u ++ w).Subperm (v ++ t) :=
  ((subperm_append_right _).mpr h).trans ((subperm_append_left _).mpr g)

theorem Subperm.flatten (h : bs.Subperm cs) : bs.flatten.Subperm cs.flatten := by
  obtain ⟨ts,hp⟩ := h.remainder
  have he := hp.flatten
  rw [List.flatten_append] at he
  exact (List.prefix_append _ _).sublist.subperm.trans he.subperm

theorem Subperm.map (h : u.Subperm v) (f : α → β) : (u.map f).Subperm (v.map f) := by
  obtain ⟨w,hp⟩ := h.remainder
  have he := hp.map f
  rw [List.map_append] at he
  exact (List.prefix_append _ _).sublist.subperm.trans he.subperm

end List

namespace VASS.Ordinary.Travel.Pricing

open Matrix

variable {d L H T M R m n q r k B : ℕ} {I J : Type}
  {Q : Query d J} {A : I → Arc d → ℤ} {p : I → ℝ} {σ b : ℝ}
  {u v w y z t : List (Arc d)} {bs zs : List (List (Arc d))}

theorem sub_copies (hu : u.Subperm v) (n : ℕ) : (copies u n).Subperm (copies v n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [copies_succ,copies_succ]
    exact hu.join ih

theorem substitute_iff : Q.substitute m w ↔ Q.accepts w ∧ w.Subperm (copies Q.word m) := by
  refine and_congr_right fun _ => ⟨?_,List.Subperm.remainder⟩
  rintro ⟨u,h⟩
  exact (List.prefix_append _ _).sublist.subperm.trans h.subperm

theorem Query.substitute.sub (h : Q.substitute m w) : w.Subperm (copies Q.word m) :=
  (substitute_iff.mp h).2

theorem Query.substitute.repeat (h : Q.substitute m w) (q : ℕ) :
    Q.substitute (q*m) (copies w q) := by
  refine substitute_iff.mpr ⟨⟨h.1.1.iterate q,fun j => ?_⟩,?_⟩
  · rw [reading_copies]
    exact mul_nonneg (Int.natCast_nonneg _) (h.1.2 j)
  · rw [← copies_mul]
    exact sub_copies h.sub q

end VASS.Ordinary.Travel.Pricing
