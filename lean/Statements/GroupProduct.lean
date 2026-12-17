import Statements.Uncovered

/-! Catalogue grouping for visits with prescribed affine levels.
The stored reading uses one common graph-bounded row throughout
a group, including its intervening visits of smaller rank. -/

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping

variable {d s : ℕ}

abbrev Representatives (d : ℕ) := ℕ → Stock d

def Transmit (H : Space d) (r t : Stock d) (e : Row d) :=
  r + liftRow e - t ∈ H

structure Levels (G : List (Arc d)) (H : Space d) (r : Representatives d) (E : ℕ) : Prop where
  bounded : ∀ p, Within (r p) E
  edges : ∀ e ∈ G, Transmit H (r e.src) (r e.dst) e.change

structure Rated (W : Journey d) (H : Space d) (r : Representatives d)
    (f : Row d) (E B : ℕ) : Prop where
  run : Run W.graph W.start W.word W.finish
  levels : Levels W.graph H r E
  entry : liftMark W.start.stock - r W.start.pc ∈ H
  size : PriceBound f B
  sign : CycleNonnegative W.graph f
  box : Store.InBox W.graph f B W.start W.word

def projectConfig (Q : ℕ) (x : Config d) : Config d :=
  ⟨Store.control Q x.pc,x.stock⟩

def productLevel (T : Stock d → ℤ → Stock d) (Q : ℕ) (r : Representatives d) (p : ℕ) :=
  T (r (Store.control Q p)) (Store.value Q p)

structure Installed (W : Journey d) (H : Space d) (r : Representatives d)
    (u : Row d) (Q E' : ℕ) (T : Stock d → ℤ → Stock d) : Prop where
  stored : W.Stored H u Q
  length : (Store.product W.graph u Q).length ≤ W.graph.length * Store.width Q
  levels : Levels (Store.product W.graph u Q) (wall H u) (productLevel T Q r) E'
  entry : liftMark W.start.stock -
    productLevel T Q r (Store.liftConfig u Q W.start).pc ∈ wall H u
  exit : liftMark W.finish.stock -
    productLevel T Q r (Store.liftConfig u Q W.finish).pc ∈ wall H u
  injective : ∀ G, G ⊆ Store.product W.graph u Q → ∀ p q,
    SameComponent G p q → Store.control Q p = Store.control Q q → p = q
  recover : ∀ x w y, Run (Store.product W.graph u Q) x w y →
    Run W.graph (projectConfig Q x) (w.map (Store.project Q)) (projectConfig Q y)

structure Route (W : Fin s → Journey d) (H : Space d) (r : Fin s → Representatives d)
    (f : Fin s → Row d) (C : Finset (Stock d)) (M E B : ℕ) : Prop where
  small : SmallSpace H M
  positive : Grouping.Positive H
  active : ∀ i, Active H (f i)
  order : ∀ i j, i ≤ j → Increasing H (f i) (f j)
  visits : ∀ i, (W i).Rated H (r i) (f i) E B
  listed : ∀ i, effects (W i).graph ⊆ C
  bounded : ∀ i, SmallEffects (effects (W i).graph) M

def GroupProduct (W : Fin s → Journey d) (H : Space d) (r : Fin s → Representatives d)
    (f : Fin s → Row d) (M E B : ℕ) (i : Fin s) :=
  let N := minorSize d M
  let Q := readingSize d M N E B
  ∃ (u : Row d) (T : Stock d → ℤ → Stock d),
    PriceBound u N ∧ wall H u = wall H (f i) ∧ SmallSpace (wall H u) (generatorSize d M N) ∧
    (∀ a z x, x - T a z ∈ wall H u ↔ x-a ∈ H ∧ evaluate u x = z) ∧
    (∀ a b e z, Transmit H a b e →
      Transmit (wall H u) (T a z) (T b (z + pairing u e)) e) ∧
    ∀ j ∈ band H f i, Aligned H u (f j) ∧
      (W j).Installed H (r j) u Q (representativeSize d M N E Q) T

def GroupingLemma : Prop :=
  ∀ {d s : ℕ} (W : Fin s → Journey d) (H : Space d) (r : Fin s → Representatives d)
    (f : Fin s → Row d) (C : Finset (Stock d)) (M E B : ℕ),
    Route W H r f C M E B →
    ∃ S, Groups H C (fun i => effects (W i).graph) f S ∧
      (∀ i ∈ S, GroupProduct W H r f M E B i) ∧
      ∀ k, (∃ i ∈ S, k ∈ band H f i) ∨ (W k).Shrunk H M E B

end VASS.Ordinary.Journey
