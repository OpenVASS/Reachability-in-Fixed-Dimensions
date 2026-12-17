import Proofs.Upper.EvenMachine.Phases

namespace VASS.Ordinary.EvenMachine

open Bounds Numerical Printer

variable {p : ℕ → Prop}

theorem core (hp : Selects p) (c : ℕ) :
    ∃ q t, Within (schedule hp) t ∧ ∀ w, Pure q (t w)
      (0 :: Printer.inputs w) (encode (output p c w) :: Printer.inputs w) := by
  obtain ⟨b,tb,hb,eb⟩ := prepare_index hp 2
  obtain ⟨x,tx,hx,ex⟩ := prepare_arg hp c
  obtain ⟨z,tz,hz,ez⟩ := prepare_index hp 1
  obtain ⟨q,a,eq⟩ := interpreter
  obtain ⟨r,tr,hr,er⟩ := finish hp c
  have hq := loop_within (index_within hp) (limit_within hp c) a
  refine ⟨b ;;ₚ .fresh (bypass x ;;ₚ .fresh (bypass (bypass z) ;;ₚ q ;;ₚ r)),
    _,hb.add (hx.add (hz.add (hq.add hr))),fun w => ?_⟩
  have he := eq (clockIndex p w) (elementary c w.length) (Printer.inputs w)
  exact (eb w).seq ((ex w).bypass.seq
    ((ez w).bypass.bypass.seq (he.seq (er w))).fresh).fresh

theorem io_within (hp : Selects p) (c : ℕ) {t : Word → ℕ} (ht : Within (schedule hp) t) :
    Within (schedule hp) (fun w => programTime w (output p c w) (t w)) := by
  have hn := length_within hp
  have hw : Within (schedule hp) encode :=
    ((Within.const 2).pow (hn.add (.const 1))).lower fun w => (encode_lt w).le
  exact (read_small hn).add (ht.add ((((hw.mul (.const 2)).add (.const 1)).add
    ((hn.mul (.const 2)).add (.const 1))).add (write_small (output_within hp c))))

/-- The entire program, including input and output, has empty
initial and final counter stacks. A single bound holds for every
word and covers the cost of evaluating the cutoff itself. -/
theorem decision (hp : Selects p) :
    ∃ q c, ∀ w, ∃ b, Printer.Run q (limit p c w) [] [] w [] [b] ∧ (selected p w ↔ b = true) := by
  obtain ⟨c,hc⟩ := policy_correct
  obtain ⟨q,t,ht,hq⟩ := core hp c
  obtain ⟨a,ha⟩ := io_within hp c ht
  refine ⟨program q,a,fun w => ⟨reply p w (limit p c w),?_,hc p hp w⟩⟩
  exact (program_run (w := w) (v := output p c w) (hq w)).more (ha w)

theorem multitape (hp : Selects p) :
    ∃ (q r c : ℕ) (M : Transducer q r), ∀ w, ∃ b,
      M.prints w [b] (limit p c w) ∧ (selected p w ↔ b = true) := by
  obtain ⟨u,c,hu⟩ := decision hp
  obtain ⟨q,r,M,hM⟩ := realize_program u
  obtain ⟨a,ha⟩ := (limit_within hp c).add (.const 1)
  refine ⟨q,r,a,M,fun w => ?_⟩
  obtain ⟨b,hb,he⟩ := hu w
  exact ⟨b,hM hb (ha w),he⟩

end VASS.Ordinary.EvenMachine
