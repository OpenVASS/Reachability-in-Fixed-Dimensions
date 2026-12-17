import Statements.Lineup
import Statements.Catalogue

/-! From actual central visits to the chain alternative. Each
reported price can be stored separately, or grouped when a
positive space and compatible levels are given. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

noncomputable section

variable {d h l r c M N P R W S Q T D E : ℕ} {I : Panel d l r}

structure History (d l : ℕ) where
  visit : Fin l → Journey d
  stock : Fin (l+1) → Stocking d

def History.z (H : History d l) (k : Fin (l+1)) (j : Fin d) : ℝ := H.stock k j

namespace Panel

structure Original (I : Panel d l r) (H : History d l) (M E : ℕ) : Prop where
  visits : 0 < l
  sides : I.ends.Design I.active I.left I.right E
  start : ∀ j, |I.expected false j - H.z 0 j| ≤ (E : ℝ)
  finish : ∀ j, |H.z (Fin.last l) j - I.expected true j| ≤ (E : ℝ)
  actual : ∀ k, (H.visit k).Old (I.stem.weighted I.period k) (H.z k.castSucc) (H.z k.succ)
    I.period (2^M) (2^M) E

def fractions (D : ℕ) (m : Fin l → Fin r → ℕ) (k : Fin l) (j : Fin r) :=
  (m k j : ℝ) / D

def error (M E : ℕ) := Journey.error (2^M) (2^M) E

def limit (d l M R E : ℕ) :=
  let a := 2*Lineup.volume M
  let b := Assembly.coeff (room M)
  let Y := dualSize a a a b
  let e := Assembly.rhs R (room M) + error M E
  (a+a)*Y*e + a*Y*(e + (l+1)*(d*b)*e)

def boxSize (d l M R E m : ℕ) :=
  visitBox d (Lineup.priceLimit M) (2^M) E (limit d l M R E) m

structure Product (J K : Journey d) (f : Row d) (b L : ℕ) (H : Space d) : Prop where
  graph : K.graph = Store.product J.graph f b
  start : K.start.stock = J.start.stock
  finish : K.finish.stock = J.finish.stock
  exact : K.word.map (Store.project b) = J.word
  run : Run K.graph K.start K.word K.finish
  size : K.graph.length ≤ L * Store.width b
  steps : BoundUpdates K.graph L
  rank : ∀ G, G ⊆ K.graph → cycleRank G < dimension H
  project : ∀ x y n, Connects K x y n → Connects J x y n

structure Reported (I : Panel d l r) (H : History d l) (M R E : ℕ)
    (m : Fin l → Fin r → ℕ) (f : Fin l → Row d) : Prop where
  prices : Report (I.interval (fractions I.period m) H.z) f (Lineup.priceLimit M) (limit d l M R E)
  totals : ∀ k, Erased (H.visit k).graph (H.visit k).word
    ((I.interval (fractions I.period m) H.z).gain k)
  store : ∀ k, let b := boxSize d l M R E (H.visit k).graph.length
    (H.visit k).Stored I.stem.space (f k) b ∧
    ∃ K, Product (H.visit k) K (f k) b (2^M) I.stem.space
  group : ∀ r A U, Journey.Layout H.visit I.stem.space r A U (2^M) (2^M) →
    Journey.Grouped H.visit I.stem.space r f A U
      (Lineup.priceLimit M + boxSize d l M R E (2^M)) (2^M) (2^M)

end Panel

def ReportRule : Prop :=
  ∃ c, ∀ {d h : ℕ} (L : Lineup d h) (M P R N W S Q T : ℕ)
    (H : (i : Fin h) → History d (L.len i)) (E : Fin h → ℕ),
    0 < N → Scale P R W S Q T → W ≤ 2^M → Lineup.threshold M ≤ P →
    L.Prepared c M R N W S Q T → (∀ i, (L.panel i).Original (H i) M (E i)) →
    L.chain.Closed (Lineup.lengthBound h M N S T) ∨ L.LowMark M R ∨
    ∃ i m f, (L.panel i).Reported (H i) M R (E i) m f

end
end VASS.Ordinary.Raw.Terminal
