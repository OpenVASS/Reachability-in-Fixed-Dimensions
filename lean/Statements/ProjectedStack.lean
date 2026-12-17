import Statements.MiddleList

/-! The stack on the waiting counters in TQ §4.2. There is one
return per edge, possibly empty. A nonempty return is based at
its closing cut. The matching prefix estimate is on all counters. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V U M p q n : ℕ} {G w u v r c t : List (Arc d)} {x y z : Config d}
  {W : Finset (Fin d)} {A : Chunk d} {a : Arc d} {cs : List (List (Arc d))}

def marking (x : Config d) : Row d := fun i => x.stock i

inductive Pops (G : List (Arc d)) (W : Finset (Fin d)) (x : Config d) (M : ℕ) :
    List (Arc d) → List (List (Arc d)) → List (Arc d) → Prop
  | nil : Pops G W x M [] [] []
  | push {w cs r t c} {a : Arc d} :
      Pops G W x M w cs r → r ++ [a] = t ++ c → t.length ≤ M →
      Walk G x.pc t a.dst → Legal W (marking x) t →
      Return G W W (marking x + effect (w ++ [a])) a.dst c →
      Pops G W x M (w ++ [a]) (cs ++ [c]) t

structure Closing (G : List (Arc d)) (W : Finset (Fin d)) (x : Config d)
    (w : List (Arc d)) (cs : List (List (Arc d))) (M V : ℕ) : Prop where
  stack : ∃ r, Pops G W x M w cs r
  count : cs.length = w.length
  atCut : ∀ n c, cs[n]? = some c → ∃ y, Run G x (w.take (n+1)) y ∧
    Return G W W (marking y) y.pc c
  residual : ∀ n, ∃ r, r.length ≤ M ∧ (w.take n).Perm (r ++ (cs.take n).flatten)
  error : ∀ n i, (effect (w.take n) i - effect (cs.take n).flatten i).natAbs ≤ M*V

def ProjectedStack : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (W : Finset (Fin d)) (x y : Config d)
    (w : List (Arc d)) (L V U : ℕ),
    Run G x w y → G.length ≤ L → BoundUpdates G V → (∀ i ∈ W, Limited G x w i U) →
    ∃ cs, Closing G W x w cs (storedSize d L U) V

end VASS.Ordinary.Raw.Terminal
