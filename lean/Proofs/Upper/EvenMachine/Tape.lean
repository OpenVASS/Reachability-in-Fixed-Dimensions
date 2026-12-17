import Statements.EvenComplete
import Proofs.Upper.EvenMachine.Multitape
import Proofs.Upper.SingleTape.Theorem

/-! Apply the single-tape compiler to the full program. Its
coefficient, finite control and transitions are fixed before
the word. The square is absorbed at the input-dependent level. -/

namespace VASS.Ordinary.EvenMachine

variable {p : ℕ → Prop}

theorem on_tape (hp : Selects p) :
    ∃ (q c : ℕ) (M : TapeMachine q), ∀ w, ∃ b,
      M.answers w (limit p c w) b ∧ (selected p w ↔ b = true) := by
  obtain ⟨u,c,hu⟩ := decision hp
  obtain ⟨q,C,M,hM⟩ := SingleTape.realize_code u
  obtain ⟨a,ha⟩ := quadratic_within hp c C
  refine ⟨q,a,M,fun w => ?_⟩
  obtain ⟨b,hb,hr⟩ := hu w
  exact ⟨b,(hM hb).later (ha w),hr⟩

theorem uniform_tape : UniformTape := by
  obtain ⟨q,c,M,hM⟩ := on_tape selects_all
  refine ⟨q,c,M,?_,?_⟩
  · intro d A hd he
    obtain ⟨b,hb,hr⟩ := hM (pack A)
    rw [limit,clock_valid selects_all (d := d) ⟨hd,he⟩ ⟨A,rfl⟩] at hb
    exact ⟨b,hb,(selected_pack ⟨hd,he⟩ A).symm.trans hr⟩
  · intro w hw
    obtain ⟨b,hb,hr⟩ := hM w
    rwa [limit,clock_empty (no_parse hw),reject hw hr] at hb

theorem fixed_tape : FixedTape := by
  intro d hd he
  obtain ⟨q,c,M,hM⟩ := on_tape (selects_one (d := d) ⟨hd,he⟩)
  refine ⟨q,c,M,fun w => ?_⟩
  obtain ⟨b,hb,hr⟩ := hM w
  exact ⟨b,hb.later (F_index (clock_fixed (d := d) ⟨hd,he⟩ w) _),
    (selected_one d w).symm.trans hr⟩

theorem elementary_le_pad {k : ℕ} (hk : 3 ≤ k) (c n : ℕ) :
    elementary c n ≤ pad k c n := by
  have h (i : ℕ) : (F 2)^[i] (n+c) ≤ (F (k-1))^[i] (n+c) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (F_mono 2 ih).trans (F_index (by omega) _)
  exact h c

theorem binary_membership (d : ℕ) (hd : 6 ≤ d) (he : d % 2 = 0) :
    TapeTime (d/2) (language d) := by
  obtain ⟨q,c,M,hM⟩ := fixed_tape d hd he
  refine ⟨q,c,M,fun w => ?_⟩
  obtain ⟨b,hb,hr⟩ := hM w
  exact ⟨b,hb.later (F_mono _ (elementary_le_pad (by omega) _ _)),hr⟩

end VASS.Ordinary.EvenMachine
