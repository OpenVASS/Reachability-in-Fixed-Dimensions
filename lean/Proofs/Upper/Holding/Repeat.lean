import Statements.Holding
import Proofs.Upper.Protection.Theorem

namespace VASS.Ordinary.Travel

variable {d M : ℕ} {u v w : List (Arc d)} {S : Finset (Fin d)} {x : Row d}

theorem Below.append (h : Below S x u M) (g : Below S x v M)
    (hz : Restores S u) : Below S x (u ++ v) M := by
  intro a b he i hi
  rcases List.append_eq_append_iff.mp he with ⟨t,ht,hv⟩ | ⟨t,ht,_⟩
  · rw [ht,effect_append,hz i hi,zero_add]
    exact g t _ hv i hi
  · exact h _ _ ht i hi

theorem Below.copies (h : Below S x w M) (hz : Restores S w) (q : ℕ) :
    Below S x (Ordinary.copies w q) M := by
  induction q with
  | zero =>
    intro a b he i hi
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp he.symm
    exact h [] w rfl i hi
  | succ q ih =>
    rw [copies_succ]
    exact h.append ih hz

end VASS.Ordinary.Travel

namespace VASS.Ordinary.Travel.Pricing

variable {d L M H R E W D m n q B C : ℕ} {I J K : Type}
  {t : Term d I J} {Q : Query d J} {b T : ℝ} {w u v f : List (Arc d)}
  {bs cs zs : List (List (Arc d))} {e y : Holding d}

open Raw.Plane

theorem Query.Small.below (h : Q.Small M) (hr : Q.Ready L) :
    Below Q.guard (Raw.Terminal.marking Q.base) Q.word (M + M*L) := by
  intro a b he i hi
  have ha : a ⊆ Q.graph := (List.append_subset.mp (he ▸ hr.allowed.1.trace.subset)).1
  have hu := effect_bound ha i L (fun _ e => hr.updates _ e i)
  have hs := h.1
  rw [he,List.length_append] at hs
  have hv := hu.trans (Nat.mul_le_mul_right L ((Nat.le_add_right _ _).trans hs))
  have hi' := h.2 i hi
  unfold Raw.Terminal.marking
  omega

namespace Holding

@[simp] theorem multiply_inventory (q : ℕ) (e : Holding d) :
    (multiply q e).inventory = copies e.inventory q := by
  cases e with
  | walk => rfl
  | pile => exact repeatList.flatten ..

@[simp] theorem multiply_peak (q : ℕ) (e : Holding d) :
    (multiply q e).peak = e.peak := by cases e <;> rfl

@[simp] theorem multiply_active (q : ℕ) (e : Holding d) :
    (multiply q e).active = e.active := by cases e <;> rfl

theorem sound.multiply (h : e.sound Q B) (q : ℕ) : (multiply q e).sound Q B := by
  cases e with
  | walk w M =>
    obtain ⟨⟨hr,ht⟩,hm⟩ := h
    refine ⟨⟨hr.iterate _,?_⟩,hm.copies hr.zero _⟩
    intro j
    rw [reading_copies]
    exact mul_nonneg (Int.natCast_nonneg _) (ht j)
  | pile bs => exact fun _ hi => h _ (repeatList.subset _ _ hi)

end Holding

end VASS.Ordinary.Travel.Pricing
