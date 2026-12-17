import Proofs.Complexity.Addresses
import Proofs.Complexity.Encoding
import Proofs.Complexity.Tape
import Proofs.Lower

/-!
The reduction can print a concrete list of numbered edges within the
predecessor bound. No part of the proof uses reachability in the printer.
-/

namespace VASS

open Numerical

variable {X : Type} {V : (X → ℕ) → Prop} {d k : ℕ}

theorem Arithmetic.computes {f : X → ℕ} (h : Arithmetic V f) : Computes k V f :=
  Computes.arithmetic (u := id) h (fun _ he => Computes.var he)

theorem copies_down (p : Program (Fin d)) (n : ℕ) :
    p.copies n = Program.down (fun _ => p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Program.copies,Program.down,ih]

theorem Printable.edges (i : Fin d) {p : X → Program (Fin d)} (h : Printable V p) :
    Render k d V (fun x => (p x).graph i) := by
  induction h with
  | const p => exact .const _
  | seq _ _ h g =>
    exact ((((h.left.append g.right).append (.const _)).append (.const _)).append (.const _))
  | alt _ _ h g =>
    exact (((((h.left.append g.right).append (.const _)).append (.const _)).append
      (.const _)).append (.const _))
  | star _ h => exact ((((h.left.append (.const _)).append (.const _)).append
      (.const _)).append (.const _))
  | @copies X V p n _ hn ih =>
    simp only [copies_down]
    apply render_down (p := fun z : X × ℕ => p z.1) hn.computes
    exact ih.subst (u := Prod.fst) (fun _ h => (Computes.var h).fst)
  | down _ hn ih => exact render_down hn.computes ih

theorem Printable.predecessor (hk : 3 ≤ k) (i : Fin d) {p : Word → Program (Fin d)}
    (h : Printable (inputs k) p) : PredecessorTime k (fun w => serialize ((p w).graph i)) := by
  have he := (h.edges (k := k) i).written.encode
  exact work_bound hk (he.subst (u := id) (input_ok k))

theorem Hard.tape (hk : 3 ≤ k) (h : Hard k d) : TapeHard k d := by
  intro L hL
  obtain ⟨i,p,hp,he⟩ := h L (hL.inClass hk)
  exact ⟨_,hp.predecessor hk i,he⟩

/-- The lower bound with deterministic tape input time and explicit
numerical output time, including expansion into the edge list. -/
theorem tape_lower_bound : TapeLowerBound :=
  fun d hd => (lower_bound d hd).tape (by omega)

end VASS
