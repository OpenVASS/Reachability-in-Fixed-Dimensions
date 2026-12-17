import Statements.MixedRoute

/-! What an original or a scanned interval contributes to the
common call. A late original price is charged only one child, even
when the terminal bound is chosen after the original depth test. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear Linear.Grouping

noncomputable section

variable {d l : ℕ}

def Original (F : Journey d) (P B b : ℕ) :=
  ∀ M s K, B ≤ s → s ≤ K →
    Head.Into F P (elementary b (P+K)) ∨ Provides F M s K

def Originals : Prop :=
  ∃ a b, ∀ {d : ℕ} (F : Journey d) (P : ℕ),
    d ≤ P → Chain.Ready P (.visit F) → cycleRank F.graph = d →
    Head.Split F P (elementary a P) ∨ Original F P (elementary a P) b

def Low (F : Journey d) (J W V : Finset (Fin d)) (K : ℕ) :=
  (∃ i ∈ J \ W, F.start.stock i ≤ K) ∨ (∃ i ∈ J \ V, F.finish.stock i ≤ K)

def Charge (F : Journey d) (H : Space d) (T : Track d l) (E s K : ℕ) :=
  ∃ r, ∃ Z : Panel d l r, Z.old = F ∧ Z.stem.space = H ∧ Bill Z T.history E s K

def Scanned : Prop :=
  ∀ {d l P M h E B s K : ℕ} (F : Journey d) (H : Space d) (J W V : Finset (Fin d))
    (T : Track d l), HasScan F H J W V T P M h E → M ≤ B → B ≤ s → K ≤ h →
    Low F J W V K ∨ Charge F H T E s K ∨ Provides F B s K

end
end VASS.Ordinary.Raw.Terminal.Mixed
