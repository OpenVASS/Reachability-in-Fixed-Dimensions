import Statements.MovementPlan
import Proofs.Upper.TimedSites.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n k L V h s U B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J D W : Finset (Fin d)} {H : Space d} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {m : Fin n → Stock d}
  {cs : List (Chunk d)} {α : Stock d} {N : ℕ}

namespace MovementPlan

variable {Z : MovementPlan d} {m : List (MovementPlan d)} {X h₀ : ℕ}

/-- Only the payment estimates are needed when propagating the stock.
Both direct placements and staged placements provide these. -/
structure Charges (J : Finset (Fin d)) (E B : ℕ) (Z : MovementPlan d) : Prop where
  count : Z.sites.length ≤ B
  paid : ∀ i ∈ J \ Z.part.waiting, ∀ u v, Z.sites = u ++ v →
    -(E : ℝ) ≤ (Z.part.start.stock i : ℝ) + billSum u i
  finish : ∀ i, |(Z.part.start.stock i : ℝ) + billSum Z.sites i - Z.part.finish.stock i| ≤ E

theorem Costs.charges (h : Costs G J L E B Z) : Charges J E B Z :=
  ⟨Timed.count h,Timed.paid h,Timed.finish h⟩

theorem Charges.reset (h : Charges J E B Z) (hc : Z.part.Good G s h₀ U)
    (ha : ∀ i, |α i - Z.part.start.stock i| ≤ X) :
    ∀ i, |Z.following α i - Z.part.finish.stock i| ≤ (↑(X+(U+E)) : ℝ) := by
  intro i
  rw [following]
  split
  · rename_i hi
    have hu := hc.ceiling _ (Finset.mem_sdiff.mp hi).1 _ [] _ (List.append_nil _).symm hc.run
    rw [zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast show Z.part.finish.stock i ≤ X+(U+E) by omega
  rw [Nat.cast_add,Nat.cast_add,abs_le]
  have h₁ := abs_le.mp (ha i)
  have h₂ := abs_le.mp (h.finish i)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) U]

theorem test (hs : Sweep G s h U W x w y cs) (he : m.map part = cs)
    (hc : ∀ Z ∈ m, Charges J E B Z)
    (hb : X + cs.length*(U+E) ≤ N)
    (ha : ∀ i, |α i - x.stock i| ≤ X) : Tests J N α m := by
  induction hs generalizing m X α with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp he
    trivial
  | @cons C y w t hC hs ih =>
    cases m with
    | nil => contradiction
    | cons Z m =>
      obtain ⟨rfl,he'⟩ := List.cons.inj he
      have hz := hc Z List.mem_cons_self
      rw [List.length_cons,Nat.succ_mul] at hb
      refine ⟨?_,ih he' (fun _ hm => hc _ (List.mem_cons_of_mem _ hm))
        (show X + (U+E) + t.length*(U+E) ≤ N by omega) (hz.reset hC ha)⟩
      intro i hi u v h₁
      have h₂ := hz.paid _ hi u v h₁
      have h₃ := (abs_le.mp (ha i)).1
      have h₄ : (X : ℝ)+E ≤ N := by exact_mod_cast show X+E ≤ N by omega
      linarith

end MovementPlan
end VASS.Ordinary.Raw.Terminal
