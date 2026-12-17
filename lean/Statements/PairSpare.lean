import Statements.PairReturn
import Statements.SpareEases

/-! A failure certificate is a sublist between two actual cuts.
The two retained coordinates detect nonnegativity on the whole smaller
set. An obstruction is fast growth there or a positive residual exceeding
the requested fraction of the old positive movement. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n t : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R T : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

noncomputable def spareCost (D R : Finset (Fin d)) (α : ℝ) (p : List (Stock d)) : Stock d :=
  fun i => if i ∈ D \ R then α * (expense p i + p.sum i) / 2 else 0

def Excess (I : Letter d P) (D R : Finset (Fin d)) (α : ℝ) (p : List (Stock d)) :=
  ∃ v, I.admits v ∧ (∃ q, Preserves p (q++[v])) ∧ (∀ i ∈ R, v i ≤ 0) ∧
    ∃ i ∈ D \ R, α * (expense p i + p.sum i) < 2*v i

def Obstruction (H : Space d) (D : Finset (Fin d)) (I : Letter d P) (t L : ℕ)
    (α : ℝ) (x : Stock d) (p : List (Stock d)) :=
  ∃ R T, R ⊂ D ∧ T ⊆ R ∧ rankOn H R = 2 ∧ T.card = 2 ∧ Sufficient H T R ∧
    x ∈ H ∧ p ≠ [] ∧ (∀ z ∈ p, z ∈ H) ∧ Ledger.Paid R x p ∧ FreeOrder (D \ R) x p ∧
    (∀ i ∈ D \ R, t * travel D p ≤ x i) ∧ (∀ i ∈ R, x i < t * travel D p) ∧
    (L * mass T x < mass T (x+p.sum) ∨ Excess I D R α p)

def Alert (H : Space d) (D : Finset (Fin d)) (I : Letter d P) (t L : ℕ)
    (α : ℝ) (x : Stock d) (p : List (Stock d)) :=
  ∃ u q v, p = u ++ q ++ v ∧ Obstruction H D I t L α (x+u.sum) q

def Alerts (H : Space d) (D : Finset (Fin d)) (t L : ℕ)
    (α : ℝ) (x : Stock d) (cs : List (Visit d P)) :=
  ∃ us C vs, cs = us ++ C::vs ∧ Alert H D C.letter t L α (x+(moves us).sum) C.moves

def Exposure (D : Finset (Fin d)) (t n : ℕ) (α : ℝ)
    (x : Stock d) (p : List (Stock d)) (c : Stock d) :=
  ∀ i, 0 ≤ c i ∧ 2*c i ≤ α * (expense p i + p.sum i) ∧
    (i ∈ D → t*c i ≤ n * (x i + expense p i))

end VASS.Ordinary.Raw.Terminal.Redemption
