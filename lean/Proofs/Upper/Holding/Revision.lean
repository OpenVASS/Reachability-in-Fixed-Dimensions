import Statements.Holding
import Proofs.Upper.Protection.Theorem

namespace VASS.Ordinary.Travel.Pricing

variable {d L M H R E W D m n q B C : ℕ} {I J K : Type}
  {t : Term d I J} {Q : Query d J} {b T : ℝ} {w u v f : List (Arc d)}
  {bs cs zs : List (List (Arc d))} {e y : Holding d}

theorem WeakBlock.mono {G : List (Arc d)} {S : Finset (Fin d)} {A : J → Arc d → ℤ}
    (h : WeakBlock G S A B w) (hb : B ≤ C) : WeakBlock G S A C w :=
  ⟨h.toBlock.mono hb,h.nonempty,h.tests⟩

namespace Holding

theorem sound.mono (h : e.sound Q B) (hb : B ≤ C) : e.sound Q C := by
  cases e with
  | walk => exact h
  | pile => exact fun _ hi => (h _ hi).mono hb

theorem sound.subset (h : e.sound Q B) : e.inventory ⊆ Q.graph := by
  cases e with
  | walk => exact h.1.1.trace.subset
  | pile =>
    intro a ha
    obtain ⟨u,hu,ha⟩ := List.mem_flatten.mp ha
    exact (h u hu).sub ha

theorem sound.tests (h : e.sound Q B) (j : J) : 0 ≤ reading (Q.test j) e.inventory := by
  cases e with
  | walk => exact h.1.2 j
  | pile => exact WeakBlock.pos h (List.Subset.refl _) j

theorem Revision.stay (h : e.sound Q B) (C : ℕ) : Revision Q C e e [] := by
  refine ⟨by simp,?_⟩
  cases e with
  | walk => exact ⟨h.1,h.2,Nat.le_add_right _ _⟩
  | pile => exact .refl _

theorem Revision.active (h : Revision Q C e y f) : y.active = e.active := by
  cases e <;> cases y
  · rfl
  · exact False.elim h.change
  · exact False.elim h.change
  · rfl

theorem Revision.peak (h : Revision Q C e y f) : y.peak ≤ e.peak + C := by
  cases e <;> cases y
  · exact h.change.2.2
  · exact False.elim h.change
  · exact False.elim h.change
  · exact Nat.zero_le _

theorem Revision.mono (h : Revision Q C e y f) (hb : C ≤ B) : Revision Q B e y f := by
  refine ⟨h.split,?_⟩
  cases e <;> cases y
  · exact ⟨h.change.1,h.change.2.1,h.change.2.2.trans (Nat.add_le_add_left hb _)⟩
  · exact False.elim h.change
  · exact False.elim h.change
  · exact h.change

theorem Revision.sub (h : Revision Q C e y f) : y.inventory.Subperm e.inventory :=
  (List.prefix_append _ _).sublist.subperm.trans h.split.subperm

theorem Revision.diff (h : Revision Q C e y f) : f.Subperm e.inventory :=
  (List.suffix_append _ _).sublist.subperm.trans h.split.subperm

theorem Revision.sound (h : Revision Q C e y f) (hs : e.sound Q B) : y.sound Q B := by
  cases e <;> cases y
  · exact ⟨h.change.1,h.change.2.1⟩
  · exact False.elim h.change
  · exact False.elim h.change
  · exact fun _ hi => hs _ (h.change.subset hi)

end Holding

end VASS.Ordinary.Travel.Pricing
