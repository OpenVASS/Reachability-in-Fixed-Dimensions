import Proofs.Transducer.Steps
import Proofs.Complexity.Input

/-! Register and input bounds for the linked program, with a polynomial
overhead bridge from a single-tape compiler to the hierarchy clock. -/

namespace VASS.SingleTape

open Printer Bounds

theorem steps_growth {f : Table} {t i j : ℕ} {x y : Reg} {u v a : Word}
    (h : Steps f t i j x y u v a) : (∀ l, y l ≤ x l + t) ∧ v.length ≤ u.length := by
  induction h with
  | @one i x u a h =>
    constructor
    · intro l
      cases he : a.motion l <;> simp only [he, adjust] <;> omega
    · split <;> simp [List.length_tail]
  | seq _ _ ih₁ ih₂ =>
    refine ⟨fun l => ?_, ih₂.2.trans ih₁.2⟩
    exact ((ih₂.1 l).trans (Nat.add_le_add_right (ih₁.1 l) _)).trans_eq (Nat.add_assoc _ _ _)
  | more _ ht ih =>
    exact ⟨fun l => (ih.1 l).trans (Nat.add_le_add_left ht _), ih.2⟩

theorem steps_budget {f : Table} {t i j : ℕ} {x y : Reg} {u v a : Word}
    (h : Steps f t i j x y u v a) (B s : ℕ) (h₀ : ∀ l, x l ≤ s) (hB : s + t ≤ B) :
    ∀ l, y l ≤ B :=
  fun l => ((steps_growth h).1 l).trans ((Nat.add_le_add_right (h₀ l) t).trans hB)

theorem tape_of_compiler
    (compile : ∀ p : Code, ∃ (q C : ℕ) (M : TapeMachine q),
      ∀ {w : Word} {b : Bool} {t : ℕ},
        Run p t [] [] w [] [b] → M.answers w (C * (w.length + t + 2)^2) b) :
    ∀ k, 3 ≤ k → ∀ L : Word → Prop,
      (∃ (p : Code) (c : ℕ), ∀ w, ∃ b : Bool,
        Run p (timeBound k c w.length) [] [] w [] [b] ∧ (L w ↔ b = true)) → TapeTime k L := by
  intro k hk L h
  obtain ⟨p, c, hp⟩ := h
  obtain ⟨q, C, M, hM⟩ := compile p
  have hn : Within (Bounds.time hk) id :=
    ⟨0, fun n => by simpa [Bounds.time, timeBound, pad] using le_F k n⟩
  have ht : Within (Bounds.time hk) (timeBound k c) :=
    ⟨c, fun _ => le_rfl⟩
  obtain ⟨b, hb⟩ := (Within.const C).mul (((hn.add ht).add (.const 2)).pow (.const 2))
  refine ⟨q, b, M, fun w => ?_⟩
  obtain ⟨a, hrun, ha⟩ := hp w
  exact ⟨a, (hM hrun).later (hb w.length), ha⟩

end VASS.SingleTape
