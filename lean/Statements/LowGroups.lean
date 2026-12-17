import Statements.WeakBlocks

/-! WA D.3. At a low cut we can permanently replace a walk by groups.
A selection from the groups can be executed with a known extra inventory.
The additional walk always starts at the original base. -/

namespace VASS.Ordinary.Travel.Pricing

variable {d : ℕ} {J : Type}

def Low (S : Finset (Fin d)) (x : Row d) (w : List (Arc d)) (H : ℕ) :=
  ∃ u v, w = u ++ v ∧ ∀ i ∈ S, x i + effect u i ≤ H

def lowSize (d L H j : ℕ) := groupSize d (liftSize d L L H) L j

def buffer (d L H T r : ℕ) :=
  let m := 2 * endSize d L L H + 1
  (L * (m * T + m * r * T) + 1) * m

def mixture (w z : List (Arc d)) (k r : ℕ) :=
  copies w (k+1) ++ copies z (k*r)

structure Grouped [Fintype J] (Q : Query d J) (w : List (Arc d)) (L H : ℕ)
    (bs : List (List (Arc d))) : Prop where
  inventory : w.Perm bs.flatten
  groups : ∀ b ∈ bs, WeakBlock Q.graph Q.guard Q.test (lowSize d L H (Fintype.card J)) b
  execute : ∀ q, 1 ≤ q → ∀ zs : List (List (Arc d)), zs ⊆ bs →
    zs.flatten.length ≤ q*w.length → ∀ r,
    ∃ y, Q.accepts y ∧ y.Perm
      (mixture (copies w q) zs.flatten (buffer d L H (q*w.length) r) r)

def LowGroups : Prop :=
  ∀ {d : ℕ} {J : Type} [Fintype J] (Q : Query d J) (L H : ℕ) (w : List (Arc d)),
    Q.Ready L → Q.accepts w → Low Q.guard (Raw.Terminal.marking Q.base) w H →
      ∃ bs, Grouped Q w L H bs

end VASS.Ordinary.Travel.Pricing
