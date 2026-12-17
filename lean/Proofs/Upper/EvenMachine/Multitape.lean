import Statements.EvenMachine
import Proofs.Upper.EvenMachine.Decision

/-! A deterministic multitape realization with no promise about
input well-formedness. In the variable-dimension realization
both the machine and its time coefficient precede d. -/

namespace VASS.Ordinary.EvenMachine

open Printer

variable {w : Word} {d : ℕ}

theorem selected_pack (hd : eligible d) (A : Instance d) :
    selected eligible (pack A) ↔ Reachable A := by
  constructor
  · rintro ⟨e,_,B,h,hr⟩
    have he := width_eq h
    subst e
    exact (language_pack A).mp ⟨B,h,hr⟩
  · exact fun h => ⟨d,hd,A,rfl,h⟩

theorem no_parse (hw : ¬inDomain w) : ¬∃ d, eligible d ∧ valid d w := by
  rintro ⟨d,hd,A,ha⟩
  exact hw ⟨d,A,hd.1,hd.2,ha⟩

theorem reject {b : Bool} (hw : ¬inDomain w) (hb : selected eligible w ↔ b = true) :
    b = false := by
  cases b with
  | false => rfl
  | true =>
    obtain ⟨d,hd,A,ha,_⟩ := hb.mpr rfl
    exact (no_parse hw ⟨d,hd,A,ha⟩).elim

theorem uniform_machine : UniformMachine := by
  obtain ⟨q,r,c,M,hM⟩ := multitape selects_all
  refine ⟨q,r,c,M,?_,?_⟩
  · intro d A hd he
    obtain ⟨b,hb,hr⟩ := hM (pack A)
    rw [limit,clock_valid selects_all (d := d) ⟨hd,he⟩ ⟨A,rfl⟩] at hb
    exact ⟨b,hb,(selected_pack ⟨hd,he⟩ A).symm.trans hr⟩
  · intro w hw
    obtain ⟨b,hb,hr⟩ := hM w
    rwa [limit,clock_empty (no_parse hw),reject hw hr] at hb

theorem fixed_machine : FixedMachine := by
  intro d hd he
  have hp := selects_one (d := d) ⟨hd,he⟩
  obtain ⟨u,c,hu⟩ := decision hp
  obtain ⟨q,r,M,hM⟩ := realize_program u
  obtain ⟨a,ha⟩ := (limit_within hp c).add (.const 1)
  refine ⟨q,r,a,M,fun w => ?_⟩
  obtain ⟨b,hb,hr⟩ := hu w
  have ht : limit (· = d) c w + 1 ≤ cutoff (d/2) a w.length :=
    (ha w).trans (F_index (clock_fixed (d := d) ⟨hd,he⟩ w) _)
  exact ⟨b,hM hb ht,(selected_one d w).symm.trans hr⟩

end VASS.Ordinary.EvenMachine
