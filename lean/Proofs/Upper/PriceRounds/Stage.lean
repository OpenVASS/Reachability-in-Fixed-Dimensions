import Statements.PriceRounds
import Proofs.Upper.SiteDivision.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

variable {e f : ℕ}

theorem Stage.pos (hs : Stage A S d e f m) : 0 < m := lt_of_lt_of_le (by norm_num) hs.large

theorem Stage.one (hs : Stage A S d e f m) : 1 ≤ m := le_trans (by norm_num) hs.large

theorem Stage.mono (hs : Stage A S d e f m) (hm : m ≤ R) : Stage A S d e f R :=
  ⟨hs.level,hs.large.trans hm,hs.width.trans hm,hs.expense.trans hm,hs.compare.trans hm,
    hs.rate.trans hm,hs.charge.trans hm⟩

theorem Rounds.head (h : Rounds d e f m (n+1) A) :
    ∃ S, Stage A S d e f m ∧ Rounds d e f m n (A.next S) := h

theorem Rounds.take (h : Rounds d e f m N A) (hn : n ≤ N) : Rounds d e f m n A := by
  induction n generalizing N A with
  | zero => trivial
  | succ n ih =>
    cases N with
    | zero => omega
    | succ N =>
      obtain ⟨S,hS,h⟩ := h.head
      exact ⟨S,hS,ih h (Nat.le_of_succ_le_succ hn)⟩

theorem Rounds.mono (h : Rounds d e f m n A) (hm : m ≤ R) : Rounds d e f R n A := by
  induction n generalizing A with
  | zero => trivial
  | succ n ih =>
    obtain ⟨S,hS,h⟩ := h.head
    exact ⟨S,hS.mono hm,ih h⟩

theorem Rounds.large (h : Rounds d e f m (n+1) A) : 100 ≤ m :=
  h.head.choose_spec.1.large

theorem Rounds.pos (h : Rounds d e f m (n+1) A) : 0 < m :=
  h.head.choose_spec.1.pos

theorem Rounds.expense (h : Rounds d e f m (n+1) A) : 2*(A.expense:ℝ)+2 ≤ m :=
  h.head.choose_spec.1.expense

theorem Rounds.compare (h : Rounds d e f m (n+1) A) : (A.comparison:ℝ) ≤ m :=
  h.head.choose_spec.1.compare

theorem Rounds.width (h : Rounds d e f m (n+1) A) : 1+2*(A.width:ℝ) ≤ m :=
  h.head.choose_spec.1.width

theorem Rounds.card [Fintype I] [Fintype O] (h : Rounds d e f m (n+1) A)
    (hx : Runs X G s U A b) : 1+2*(U.card:ℝ) ≤ m :=
  le_trans (by gcongr; exact hx.card.le) h.width

end VASS.Ordinary.Travel.Pricing
