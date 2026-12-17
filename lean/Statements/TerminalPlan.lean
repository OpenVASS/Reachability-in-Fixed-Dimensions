import Statements.TerminalScale

/-! The alternatives of CT §1 for a chain of ordinary slots and
intervals with two kinds of ends. The provisional scan can use
the two chosen numbers S and H. No finite pool, common gap or
designation error is an input to their choice. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel Linear Linear.Ordered

noncomputable section

variable {d h l r s k K c M N P R W S Q T D E H p q : ℕ}
  {I J : Type} {F : I → Journey d} {Y : J → Site d} {G : List (Arc d)}
  {U V : Finset (Fin d)} {A : Resources}


def Listed (F : I → Journey d) (s : ℕ) : Chain d → Prop
  | .visit W => ∃ i, F i = W
  | .bridge x y => ∀ i, ((y i : ℤ) - x i).natAbs ≤ s
  | .join u v => u.last = v.first ∧ Listed F s u ∧ Listed F s v

namespace Slice

variable (B : Slice d)

def Proposes (G : List (Arc d)) (Y : J → Site d) (H S : ℕ) (j : Check d) :=
  (∃ t, Y t = B.site j) ∧ (B.site j).graph ⊆ G ∧ (B.site j).pc = B.part.project j.pc ∧
  (B.site j).test = B.part.waiting ∧
    ∀ a b, B.part.script = a ++ .stop j :: b → ∀ i ∈ B.part.waiting,
      ¬Reaches B.part.old (bare a) i H →
        i ∈ (B.site j).guard ∧ min ((B.site j).old i) (allowance S : ℤ) ≤ j.bill i

structure Proposed (G : List (Arc d)) (V : Finset (Fin d)) (Y : J → Site d)
    (s H S D : ℕ) : Prop where
  peak : B.part.Prepared G s s S s H
  records : ∀ t, Script B.part.graph B.part.start t B.part.finish → marks t = B.part.stops →
    ∀ i, (D : ℤ) ∣ effect (bare t) i - effect (bare B.part.script) i
  times : B.part.stops.length ≤ s
  sites : ∀ j ∈ B.part.stops, B.Proposes G Y H S j
  active : B.part.activate ⊆ B.part.waiting
  waiting : B.part.waiting ⊆ V

end Slice

inductive ProposedRoute (G : List (Arc d)) (V : Finset (Fin d)) (Y : J → Site d)
    (s H S D : ℕ) : ℕ → ℕ → Finset (Fin d) → Row d → List (Slice d) → Prop
  | nil {p b} : ProposedRoute G V Y s H S D p p ∅ b []
  | cons {B : Slice d} {t q b} :
      B.Proposed G V Y s H S D →
      (∀ i ∈ B.part.waiting, B.part.old i ≤ b i) →
      ProposedRoute G V Y s H S D B.endAt q B.remaining B.part.target t →
      ProposedRoute G V Y s H S D B.beginAt q B.part.waiting b (B::t)

def Sides.Proposed (G : List (Arc d)) (Z : Spine d l r) (V : Finset (Fin d))
    (a b : Config d) (Y : J → Site d) (s H S D : ℕ) : Sides d → Prop
  | .fixed L B E F =>
    a.pc = Z.node 0 ∧ b.pc = Z.node (Fin.last l) ∧ L ≤ s ∧ B ≤ s ∧
      FixedInput G V a.pc L B D a.stock E ∧ FixedInput (back G) V b.pc L B D b.stock F
  | .scanned U U' t u =>
    t.length ≤ s ∧ u.length ≤ s ∧ (∀ i ∈ U, a.stock i ≤ s) ∧ (∀ i ∈ U', b.stock i ≤ s) ∧
      ProposedRoute G V Y s H S D a.pc (Z.node 0) U (fun i => a.stock i) t ∧
      ProposedRoute (back G) V Y s H S D b.pc (Z.node (Fin.last l)) U' (fun i => b.stock i) u

structure Panel.Proposed (Z : Panel d l r) (Y : J → Site d) (s H S : ℕ) : Prop where
  run : Run Z.old.graph Z.old.start Z.old.word Z.old.finish
  valid : Z.stem.Valid Z.old.graph Z.active s
  basis : Z.stem.Basis Z.period
  levels : Z.stem.Potential Z.old.graph Z.potential
  norm : ∀ p i, (Z.potential p i).natAbs ≤ s
  base : Spine.Floor Z.active Z.potential Z.old.start.pc Z.left
  records : Z.stem.Recorded Z.period Z.left Z.right (Z.ends.reference false) (Z.ends.reference true)
  sides : Z.ends.Proposed Z.old.graph Z.stem Z.active Z.old.start Z.old.finish Y s H S Z.period

namespace Lineup

variable (L : Lineup d h)

structure Proposed (F : I → Journey d) (Y : J → Site d) (s H S : ℕ) : Prop where
  count : h ≤ s
  lengths : ∀ j, (L.gap j).size ≤ s
  first : Bounded s (L.gap 0).first
  last : Bounded s (L.gap (Fin.last h)).last
  low : ∀ j, Listed F s (L.gap j)
  high : ∀ i, (L.panel i).Proposed Y s H S
  left : ∀ i, (L.gap i.castSucc).last = (L.panel i).left
  right : ∀ i, (L.gap i.succ).first = (L.panel i).right

def Small (K : ℕ) := ∃ i b j, j ∈ (L.panel i).marks b ∧ (L.panel i).stock b j ≤ K

def Priced (Z : (i : Fin h) → History d (L.len i)) (E : Fin h → ℕ) (s K : ℕ) :=
  ∃ i M R m f, (L.panel i).Reported (Z i) M R (E i) m f ∧
    s ≤ M ∧ M ≤ K ∧ priceLimit M ≤ K ∧ Panel.limit d (L.len i) M R (E i) ≤ K*(1+E i) ∧
    ∀ n ≤ 2^M, Panel.boxSize d (L.len i) M R (E i) n ≤ K*(1+E i)

end Lineup

def TerminalPlan : Prop :=
  ∃ a, ∀ {I J : Type} [Fintype I] [Fintype J] {d : ℕ}
    (F : I → Journey d) (Y : J → Site d) (s : ℕ),
    0 < s → d ≤ s → Fintype.card I ≤ s → Fintype.card J ≤ s →
    (∀ i, Ready s (.visit (F i)) ∧ cycleRank (F i).graph ≤ 3) →
    (∀ j, (Y j).Ready s) →
    let K := elementary a s
    ∃ H ≤ K, ∃ S, s ≤ S ∧ S ≤ H ∧ ∀ {h : ℕ} (L : Lineup d h)
      (Z : (i : Fin h) → History d (L.len i)) (E : Fin h → ℕ),
      L.Proposed F Y s H S → (∀ i, (L.panel i).Original (Z i) s (E i)) →
      L.chain.Closed K ∨ L.Small K ∨ L.Priced Z E s K

end
end VASS.Ordinary.Raw.Terminal
