import Statements.Unscanned
import Statements.Preparation
import Statements.ZeroGain

/-! ST §§2.1–2.2 on one orientation. The initial threshold is
independent of the old unmarked readings and of every subsequent
choice of revoked marks. A failure after the access test supplies
the entire one-sided price, with bounded readings at every cut. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d : ℕ}

structure Blocked (G : List (Arc d)) (x : Config d) (w : List (Arc d))
    (U : Finset (Fin d)) (f : Fin d → ℕ) (B X : ℕ) : Prop where
  weak : Blocks G false U f
  size : Bounded B f
  readings : ∀ u v y, w = u ++ v → Run G x u y →
    (read (signed true f) y.stock).natAbs ≤ (X+1)*B
  detects : ∀ z : Stock d, Available U z → evaluate (signed true f) z < 0

structure OpenEnd (G : List (Arc d)) (J : Finset (Fin d)) (x : Config d)
    (w u : List (Arc d)) (B D : ℕ) : Prop where
  path : Walk G x.pc u x.pc
  small : u.length ≤ B
  legal : Legal J (fun i => x.stock i) u
  mod : Access.Neutral D u
  decide : ∀ (U : Finset (Fin d)) (X : ℕ), U ⊆ J → (∀ i ∈ U, x.stock i ≤ X) →
    (∃ f, Blocked G x w U f B X) ∨
    ∃ g, Prepared G J x.pc B ⟨u,g,U⟩ ∧
      Legal U (fun i => (x.stock i : ℤ) + effect u i) g

def FixedSetup : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (J : Finset (Fin d)) (x y : Config d)
    (w : List (Arc d)) (L D : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → 0 < D → D ≤ L →
    (Instance.mk x y G).stronglyConnected → Run G x w y →
    let B := elementary c L
    (∃ i ∈ J, Limited G x w i B) ∨
    ((∃ u, OpenEnd G J x w u B D) ∧ ∃ v, OpenEnd (back G) J y (back w) v B D)

end VASS.Ordinary.Raw.Terminal
