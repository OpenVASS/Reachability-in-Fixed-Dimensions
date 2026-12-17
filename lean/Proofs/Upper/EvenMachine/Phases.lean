import Proofs.Upper.EvenMachine.Schedule

/-! Compile the two phases on either side of the hierarchy
interpreter. The saved word stays on the stack throughout. -/

namespace VASS.Ordinary.EvenMachine

open Bounds Numerical Printer

variable {p : ℕ → Prop}

theorem prepare (hp : Selects p) (f : Word → ℕ) (hf : Computes 3 wordVars f) :
    ∃ q t, Within (schedule hp) t ∧ ∀ w, Pure q (t w)
      (0 :: Printer.inputs w) (f w :: Printer.inputs w) := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨q,hq⟩ := calculate le_rfl hf _ input_access
  obtain ⟨t,ht,h⟩ := hq id List.length (input_small le_rfl)
  exact ⟨q,t,within_elem (length_within hp) ht,h⟩

theorem prepare_index (hp : Selects p) (a : ℕ) :
    ∃ q t, Within (schedule hp) t ∧ ∀ w, Pure q (t w)
      (0 :: Printer.inputs w) ((clockIndex p w+a) :: Printer.inputs w) :=
  prepare hp _ ((computes_index hp (.var (.inr rfl)) (.var (.inl rfl))).add (.const a))

theorem prepare_arg (hp : Selects p) (c : ℕ) :
    ∃ q t, Within (schedule hp) t ∧ ∀ w, Pure q (t w)
      (0 :: Printer.inputs w) (elementary c w.length :: Printer.inputs w) :=
  prepare hp _ (input_ok 3 _ (.inr (.inr ⟨c,rfl⟩)))

noncomputable def output (p : ℕ → Prop) (c : ℕ) (w : Word) := [reply p w (limit p c w)]

theorem output_within (hp : Selects p) (c : ℕ) :
    Within (schedule hp) (fun w => encode (output p c w)) := by
  apply (Within.const 3).lower
  intro w
  unfold output
  cases reply p w (limit p c w) <;> decide

theorem compute_output (hp : Selects p) (c : ℕ) :
    ∃ q t, Within (schedule hp) t ∧ ∀ w, Pure q (t w)
      (0 :: limit p c w :: (clockIndex p w+2) :: Printer.inputs w)
      (encode (output p c w) :: limit p c w :: (clockIndex p w+2) :: Printer.inputs w) := by
  let V := fun g => g = limit p c ∨ wordVars g
  let A := fun w => limit p c w :: (clockIndex p w+2) :: Printer.inputs w
  have hA : Access V A := by
    rintro _ (rfl|rfl|rfl)
    · exact ⟨0,fun _ => rfl⟩
    · exact ⟨2,fun _ => rfl⟩
    · exact ⟨3,fun _ => rfl⟩
  have hf : Computes 3 V (fun w => encode (output p c w)) :=
    computes_reply hp (.var (.inl rfl)) (.var (.inr (.inr rfl))) (.var (.inr (.inl rfl)))
  obtain ⟨_,hf⟩ := hf
  obtain ⟨q,hq⟩ := calculate le_rfl hf A hA
  let s := fun w : Word => w.length + limit p c w
  have hs := (length_within hp).add (limit_within hp c)
  have hv : ∀ g, V g → Elem s (g ∘ id) := by
    have hl : Elem s List.length := ⟨0,fun _ => Nat.le_add_right _ _⟩
    rintro _ (rfl|rfl|rfl)
    · exact ⟨0,fun _ => Nat.le_add_left _ _⟩
    · exact ((Within.const 2).pow (hl.add (.const 1))).lower fun w => (encode_lt w).le
    · exact hl
  obtain ⟨t,ht,h⟩ := hq id s hv
  exact ⟨q,t,within_elem hs ht,h⟩

theorem finish (hp : Selects p) (c : ℕ) :
    ∃ q t, Within (schedule hp) t ∧ ∀ w, Pure q (t w)
      (0 :: limit p c w :: (clockIndex p w+2) :: Printer.inputs w)
      (0 :: 0 :: encode (output p c w) :: Printer.inputs w) := by
  obtain ⟨q,t,ht,h⟩ := compute_output hp c
  have hc := ((limit_within hp c).mul (.const 2)).add (.const 1)
  have hr := replace_small (output_within hp c) ((index_within hp).add (.const 2))
  refine ⟨q ;;ₚ .under clear ;;ₚ .swap (.under replaceArg),_,ht.add (hc.add hr),fun w => ?_⟩
  exact (h w).seq ((clear_run _ _).under.seq (replace_run _ _ _).under.swap)

end VASS.Ordinary.EvenMachine
