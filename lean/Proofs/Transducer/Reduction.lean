import Proofs.Transducer.Evaluation
import Proofs.Transducer.Realization
import Proofs.Transducer.Reader
import Proofs.Transducer.Writer
import Proofs.Complexity.Printer

/-!
The transducer reads the input once, computes the encoded graph, clears
its saved inputs, and prints the bits in their original order. Translating
the program to work tapes costs one additional setup transition.
-/

namespace VASS

open Bounds Numerical

namespace Printer

def inputs (w : Word) : Stack := [encode w,w.length]

theorem input_access : Access wordVars inputs := by
  rintro f (rfl | rfl)
  · exact ⟨0,fun _ => rfl⟩
  · exact ⟨1,fun _ => rfl⟩

def program (p : Code) : Code :=
  .fresh (.fresh (.fresh (reader ;;ₚ p ;;ₚ .under (clear ;;ₚ .under clear) ;;ₚ writer)))

def programTime (w v : Word) (t : ℕ) :=
  readCost w.length + (t + (encode w*2+1 + (w.length*2+1) + writeCost (encode v)))

theorem program_run {p : Code} {t : ℕ} {w v : Word}
    (h : Pure p t (0::inputs w) (encode v::inputs w)) :
    Run (program p) (programTime w v t) [] [] w [] v := by
  have he := ((clear_run (encode w) [w.length]).seq (clear_run w.length []).under).under
    (a := encode v)
  have ho := writer_run v [0,0]
  exact ((reader_run w []).seq ((h []).seq ((he []).seq ho))).fresh.fresh.fresh

theorem input_small {k : ℕ} (hk : 3 ≤ k) :
    ∀ g, wordVars g → Small hk List.length (g ∘ id) := by
  have hn : Small hk (List.length (α := Bool)) List.length := ⟨0,fun _ => le_rfl⟩
  rintro g (rfl | rfl)
  · exact ((Within.const 2).pow (hn.add (.const 1))).lower fun w => (encode_lt w).le
  · exact hn

theorem program_small {k : ℕ} (hk : 3 ≤ k) {t : Word → ℕ} {v : Word → Word}
    (ht : Small hk List.length t) (hv : Small hk List.length (encode ∘ v)) :
    Small hk List.length (fun w => programTime w (v w) (t w) + 1) := by
  have hn : Small hk (List.length (α := Bool)) List.length := ⟨0,fun _ => le_rfl⟩
  have hw := input_small hk encode (.inl rfl)
  exact ((read_small hn).add (ht.add ((((hw.mul (.const 2)).add (.const 1)).add
    ((hn.mul (.const 2)).add (.const 1))).add (write_small hv)))).add (.const 1)

end Printer

open Printer

/-- A numerical expression using the predecessor function yields a
deterministic multitape computation within a fixed predecessor bound.
This proof obtains the bound from the expression itself. -/
theorem numerical_reduction {k : ℕ} (hk : 3 ≤ k) {v : Word → Word}
    (h : Computes k wordVars (encode ∘ v)) : ReductionTime k v := by
  obtain ⟨_,h⟩ := h
  obtain ⟨p,hp⟩ := calculate hk h Printer.inputs input_access
  obtain ⟨t,ht,hr⟩ := hp id List.length (input_small hk)
  have hv := (h.bounds hk id List.length (input_small hk)).1
  obtain ⟨c,hc⟩ := program_small hk (v := v) ht hv
  obtain ⟨q,r,M,hM⟩ := realize_program (program p)
  exact ⟨q,r,c,M,fun w => hM (program_run (w := w) (v := v w) (hr w)) (hc w)⟩

theorem TapeHard.transducer {k d : ℕ} (h : TapeHard k d) (hk : 3 ≤ k) :
    TransducerHard k d := by
  intro L hL
  obtain ⟨G,⟨t,_,he,_⟩,hg⟩ := h L hL
  exact ⟨G,numerical_reduction hk ⟨t,he⟩,hg⟩

/-- Exact zero-to-zero reachability with signed coordinate unit updates,
under deterministic predecessor-time many-one reductions. -/
theorem transducer_lower_bound : TransducerLowerBound :=
  fun d hd => (tape_lower_bound d hd).transducer (by omega)

theorem edgeWord_inj (d : ℕ) : Function.Injective (edgeWord (d := d)) :=
  fun _ _ h => serialize_inj d (congrArg encode h)

theorem reachability_hard : ReachabilityHardness := by
  intro d hd L hL
  obtain ⟨G,hg,h⟩ := transducer_lower_bound d hd L hL
  refine ⟨_,hg,fun w => (h w).trans ?_⟩
  constructor
  · exact fun e => ⟨G w,rfl,e⟩
  · rintro ⟨H,he,hh⟩
    exact (edgeWord_inj d he) ▸ hh

end VASS
