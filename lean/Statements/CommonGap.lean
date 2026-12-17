import Statements.CommonScale
import Statements.Committed

/-! A simultaneous choice of the gap for ordinary slots of rank
at most three and positions carrying lists of returns. The set g
allows other records to impose additional avoidance requirements.
The exponent k can be prescribed before seeing any old readings. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel Linear.Ordered

variable {d n : ℕ}

structure Site (d : ℕ) where
  graph : List (Arc d)
  test : Finset (Fin d)
  pc : ℕ
  old : Row d
  move : Stock d
  /-- Actual trips must restore these counters. All other tested
  counters need an earlier peak before this site can be used. -/
  guard : Finset (Fin d)

structure Site.Ready (Y : Site d) (L : ℕ) : Prop where
  length : Y.graph.length ≤ L
  updates : BoundUpdates Y.graph L
  legal : ∀ i ∈ Y.test, 0 ≤ Y.old i
  offered : (Y.guard = Y.test ∧ Offers Y.graph Y.test Y.pc Y.old Y.move) ∨
    (Y.guard ⊆ Y.test ∧ Committed Y.graph Y.test Y.guard Y.pc Y.old L Y.move)

structure Ticket (Y : Site d) (P : Pool d n) (x : Row d) (X S T Q : ℕ) : Prop where
  few : n ≤ d
  old : P.Plans Y.move
  size : ∀ z i, (P.column z i).natAbs ≤ 2^X
  block : ∀ z, ∃ b, Block Y.graph Y.test (allowance S) b ∧ effect b = P.column z
  check : ∀ i ∈ Y.test, 0 ≤ x i ∧ x i ≤ Y.old i ∧ x i ≤ allowance S
  play : ∀ D ≤ S, ∀ a : Fin n → ℕ, (∑ z, a z) ≤ S →
    ∃ w, Playback Y.graph Y.guard Y.pc x (P.move a D) T D Q Q (T*S^139) w

def CommonGap : Prop :=
  ∃ a c, ∀ {I J : Type} [Fintype I] [Fintype J] {d : ℕ} (F : I → Journey d)
    (Y : J → Site d) (g : Finset ℕ) (L W k : ℕ),
    1 ≤ L → d ≤ L → Fintype.card I ≤ L → Fintype.card J ≤ L → g.card ≤ L →
    (∀ i, Ready L (.visit (F i)) ∧ cycleRank (F i).graph ≤ 3) →
    (∀ j, (Y j).Ready L) →
    ∃ B R T, let X := B^(elementary a L)
      let S := unit R W
      let Q := quota R W
      L+W+k+2 ≤ B ∧ B ≤ X ∧ X ≤ R ∧ R ≤ elementary c (L+W+k) ∧ Avoids g B R ∧
      Scale (X^(k+1)) R W S Q T ∧
      (∀ i, ∃ A : Model d, A.Ports (F i) X R (elementary a R)) ∧
      (∀ j, ∃ (n : ℕ) (P : Pool d n) (x : Row d), Ticket (Y j) P x X S T Q)

end VASS.Ordinary.Raw.Terminal
