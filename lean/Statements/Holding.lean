import Statements.Protection
import Statements.Shortening

/-! WA D.2–D.5. One slot of the calculation is either an executable
return with a bound on its guarded readings, or a list of groups.
Only the executable returns face the height test. -/

namespace VASS.Ordinary.Travel.Pricing

variable {d : ℕ} {I J : Type}

def Query.Small (Q : Query d J) (M : ℕ) :=
  Q.word.length ≤ M ∧ ∀ i ∈ Q.guard, Q.base.stock i ≤ M

inductive Holding (d : ℕ) where
  | walk (w : List (Arc d)) (M : ℕ)
  | pile (bs : List (List (Arc d)))

namespace Holding

def inventory : Holding d → List (Arc d)
  | .walk w _ => w
  | .pile bs => bs.flatten

def peak : Holding d → ℕ
  | .walk _ M => M
  | .pile _ => 0

def active : Holding d → ℕ
  | .walk _ _ => 1
  | .pile _ => 0

def multiply (q : ℕ) : Holding d → Holding d
  | .walk w M => .walk (copies w q) M
  | .pile bs => .pile (List.replicate q bs).flatten

def high (e : Holding d) (Q : Query d J) (H : ℕ) :=
  match e with
  | .walk w _ => w ≠ [] → ¬ Low Q.guard (Raw.Terminal.marking Q.base) w H
  | .pile _ => True

def sound (e : Holding d) (Q : Query d J) (B : ℕ) :=
  match e with
  | .walk w M => Q.accepts w ∧ Below Q.guard (Raw.Terminal.marking Q.base) w M
  | .pile bs => ∀ w ∈ bs, WeakBlock Q.graph Q.guard Q.test B w

structure Revision (Q : Query d J) (C : ℕ) (e y : Holding d) (f : List (Arc d)) : Prop where
  split : (y.inventory ++ f).Perm e.inventory
  change : match e, y with
    | .walk _ M, .walk w N => Q.accepts w ∧
        Below Q.guard (Raw.Terminal.marking Q.base) w N ∧ N ≤ M + C
    | .pile bs, .pile cs => cs.Subperm bs
    | _, _ => False

variable [Fintype I]

structure Covered (e : Holding d) (t : Term d I J) (b T : ℝ) (B W D m : ℕ) : Prop where
  valid : e.sound t.query B
  sub : e.inventory.Subperm (copies t.query.word m)
  bound : match e with
    | .walk _ _ => True
    | .pile bs => Protected t b T W D m bs

def Conversion : Prop :=
  ∀ {d : ℕ} {I J : Type} [Fintype I] [Fintype J] (t : Term d I J)
    (b T : ℝ) (L R H B W D M m : ℕ) (e : Holding d),
    t.Ready L R b → 1 ≤ m → e.Covered t b T B W D m → ¬e.high t.query H →
    t.credit b m e.inventory ≤ 2*T → t.query.word.length ≤ M →
    testPower d L H (D*M) (4*W) D ≤ R →
      ∃ y : Holding d, y.inventory.Perm e.inventory ∧ y.peak ≤ e.peak ∧
        y.active < e.active ∧ y.Covered t b T (lowSize d L H (Fintype.card J)) W D m

end Holding

end VASS.Ordinary.Travel.Pricing
