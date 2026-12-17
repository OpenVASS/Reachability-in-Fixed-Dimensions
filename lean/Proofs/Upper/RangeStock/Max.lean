import Proofs.Upper.RangeStock.Score
import Mathlib.Data.List.Infix

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {M : Stock d} {f : ℝ → ℕ} {g : Stock d → ℝ}

theorem boundary (g : Stock d → ℝ) (x : Stock d) (cs : List (Visit d P)) :
    ∃ us, us <+: cs ∧ ∀ vs, vs <+: cs → g (x+(moves vs).sum) ≤ g (x+(moves us).sum) := by
  classical
  have hn : cs.inits.toFinset.Nonempty :=
    ⟨[],List.mem_toFinset.mpr ((List.mem_inits _ _).mpr List.nil_prefix)⟩
  obtain ⟨us,hu,h⟩ := Finset.exists_max_image _
    (fun vs => g (x+(moves vs).sum)) hn
  exact ⟨us,(List.mem_inits _ _).mp (List.mem_toFinset.mp hu),fun vs hv =>
    h vs (List.mem_toFinset.mpr ((List.mem_inits _ _).mpr hv))⟩

def Maximum (M x : Stock d) (cs : List (Visit d P)) :=
  ∀ i, (∀ us, us <+: cs → (x+(moves us).sum) i ≤ M i) ∧
    ∃ us, us <+: cs ∧ (x+(moves us).sum) i = M i

theorem maximum_exists (x : Stock d) (cs : List (Visit d P)) : ∃ M, Maximum M x cs := by
  choose us hu h using fun i : Fin d => boundary (fun z => z i) x cs
  exact ⟨fun i => (x+(moves (us i)).sum) i,fun i => ⟨h i,us i,hu i,rfl⟩⟩

theorem Maximum.suffix (h : Maximum M x (cs++ds))
    (g : Maximum y (x+(moves cs).sum) ds) : y ≤ M := by
  intro i
  obtain ⟨vs,hv,he⟩ := (g i).2
  rw [← he]
  simpa only [moves_append,List.sum_append,add_assoc] using
    (h i).1 (cs++vs) ((List.prefix_append_right_inj cs).mpr hv)

theorem MassCap.entry (h : MassCap T x cs β) : mass T x ≤ β := by
  simpa using h _ List.nil_prefix

theorem MassCap.left (h : MassCap T x (cs++ds) β) : MassCap T x cs β :=
  fun _ hu => h _ (List.prefix_append_of_prefix hu)

theorem MassCap.right (h : MassCap T x (cs++ds) β) : MassCap T (x+(moves cs).sum) ds β := by
  intro vs hv
  simpa only [moves_append,List.sum_append,add_assoc] using
    h (cs++vs) ((List.prefix_append_right_inj cs).mpr hv)

theorem MassCap.bound (h : MassCap T x cs β) (hp : Ledger.Paid T x (moves cs)) :
    Ceiling T x cs β := by
  intro us hu i hi
  apply le_trans _ (h us hu)
  apply le_mass hi
  obtain ⟨vs,rfl⟩ := hu
  rw [moves_append] at hp
  exact fun _ hj => hp.first.finish hj

theorem Mark.decrease (h : y ≤ M) (T : Finset (Fin d)) (L : ℕ) (α : ℝ) :
    Mark.score T M L α ≤ Mark.score T y L α := by
  have e (β) : Mark.low T M β ⊆ Mark.low T y β := by
    intro i hi
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨ht,(h i).trans he⟩
  exact Nat.add_le_add (Finset.card_le_card (e _)) (Finset.card_le_card (e _))

end Retain
end VASS.Ordinary.Raw.Terminal
