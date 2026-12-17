import Statements.Stretch

/-! The ordered terminal alternative. The old visits determine
the control graphs and cuts. A new run can choose different stocks
at all intermediate ports. The constant in the report depends on
one interval's error, even when other errors are arbitrarily large. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered

noncomputable section

variable {d h l r c M N P R W S Q T D : ℕ}

namespace Panel

variable (I : Panel d l r)

def interval (n : Fin l → Fin r → ℝ) (z : Fin (l+1) → Stock d) : Interval d l r :=
  ⟨I.stem.space,I.stem.weighted I.period,n,fun k => z k.castSucc⟩

def stock (b : Bool) := if b then I.right else I.left

def expected (b : Bool) (j : Fin d) := (I.stock b j : ℝ) + I.ends.movement b j

structure Shadow (n : Fin l → Fin r → ℝ) (z : Fin (l+1) → Stock d) (E : ℝ) : Prop where
  error : 0 ≤ E
  sides : I.ends.Design I.active I.left I.right E
  counts : ∀ k j, 0 ≤ n k j
  stocks : ∀ k i, 0 ≤ z k i
  start : ∀ j, |I.expected false j - z 0 j| ≤ E
  finish : ∀ j, |z (Fin.last l) j - I.expected true j| ≤ E
  balance : ∀ k j, |defect z (I.interval n z).gain k j| ≤ E

end Panel

structure Lineup (d h : ℕ) where
  gap : Fin (h+1) → Chain d
  len : Fin h → ℕ
  width : Fin h → ℕ
  panel : (i : Fin h) → Panel d (len i) (width i)

namespace Lineup

def interleave : (h : ℕ) → (Fin (h+1) → Chain d) → (Fin h → Journey d) → Chain d
  | 0, g, _ => g 0
  | n+1, g, p => (g 0).join ((visit (p 0)).join
      (interleave n (g ∘ Fin.succ) (p ∘ Fin.succ)))

def lengthBound (h M N S T : ℕ) := (N*M+T*S^145)*(h+1)

def volume (M : ℕ) := Assembly.envelope (Panel.room M)

def threshold (M : ℕ) := 256 * volume M * volume M

def markLimit (M R : ℕ) :=
  let a := volume M
  a * dualSize a a a (Assembly.coeff (Panel.room M)) * Assembly.rhs R (Panel.room M)

def priceLimit (M : ℕ) :=
  let a := 2*volume M
  let b := Assembly.coeff (Panel.room M)
  priceSize a (dualSize a a a b) b

def reading (d l M R : ℕ) (E : ℝ) :=
  let a := 2*volume M
  let b := Assembly.coeff (Panel.room M)
  let e := (Assembly.rhs R (Panel.room M) : ℝ) + E
  priceReading a a (dualSize a a a b) e (Visits.allowance d l b e)

variable (L : Lineup d h)

def chain := interleave h L.gap (fun i => (L.panel i).old)

structure Prepared (c M R N W S Q T : ℕ) : Prop where
  dim : d ≤ M
  count : h ≤ M
  lengths : ∀ j, (L.gap j).size ≤ M
  first : Bounded (2^(R+M)) (L.gap 0).first
  last : Bounded (2^(R+M)) (L.gap (Fin.last h)).last
  low : ∀ j, LowData M R N (L.gap j)
  high : ∀ i, (L.panel i).Ready c M W S Q T
  left : ∀ i, (L.gap i.castSucc).last = (L.panel i).left
  right : ∀ i, (L.gap i.succ).first = (L.panel i).right

def LowMark (M R : ℕ) :=
  ∃ i b j, j ∈ (L.panel i).marks b ∧ (L.panel i).stock b j ≤ markLimit M R

def Prices (M R : ℕ) (n : (i : Fin h) → Fin (L.len i) → Fin (L.width i) → ℝ)
    (z : (i : Fin h) → Fin (L.len i+1) → Stock d) (E : Fin h → ℝ) :=
  ∃ i rows, Report ((L.panel i).interval (n i) (z i)) rows (priceLimit M)
    (reading d (L.len i) M R (E i))

def Alternative : Prop :=
  ∃ c, ∀ {d h : ℕ} (L : Lineup d h) (M P R N W S Q T : ℕ) n z E,
    0 < N → Scale P R W S Q T → W ≤ 2^M → threshold M ≤ P →
    L.Prepared c M R N W S Q T → (∀ i, (L.panel i).Shadow (n i) (z i) (E i)) →
    L.chain.Closed (lengthBound h M N S T) ∨ L.LowMark M R ∨ L.Prices M R n z E

end Lineup
end
end VASS.Ordinary.Raw.Terminal
