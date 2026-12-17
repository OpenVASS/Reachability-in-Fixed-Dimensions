import Statements.HeadSeries
import Statements.ScannedInput

/-! One joint call on a sequence of arbitrary intervals. Different
intervals can use the original and the scanned proposals. Site lists
are selected before the common height and scale. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear

noncomputable section

variable {d h l r : ℕ} {I J : Type} [Fintype I]

structure Gaps (A : Head.Series d h) (F : I → Journey d) (L : ℕ) : Prop where
  pos : 0 < L
  dim : d ≤ L
  count : h ≤ L
  lengths : ∀ j, (A.gap j).size ≤ L
  first : Bounded L (A.gap 0).first
  last : Bounded L (A.gap (Fin.last h)).last
  catalogue : Fintype.card I ≤ L
  ready : ∀ i, Chain.Ready L (.visit (F i)) ∧ cycleRank (F i).graph ≤ 3
  low : ∀ j, Listed F L (A.gap j)
  left : ∀ i, (A.gap i.castSucc).last = (A.slot i).start.stock
  right : ∀ i, (A.gap i.succ).first = (A.slot i).finish.stock

def Bill (Z : Panel d l r) (T : History d l) (E s K : ℕ) :=
  ∃ M R m f, Z.Reported T M R E m f ∧
    s ≤ M ∧ M ≤ K ∧ R ≤ K ∧ Lineup.priceLimit M ≤ K ∧
    ∀ n ≤ 2^M, Panel.boxSize d l M R E n ≤ K*(1+E)

structure Clear (F : Journey d) (Y : J → Site d) (s H S K : ℕ)
    (Z : Panel d l r) (T : History d l) (E : ℕ) : Prop where
  old : Z.old = F
  propose : Z.Proposed Y s H S
  history : Z.Original T s E
  high : ∀ b j, j ∈ Z.marks b → K < Z.stock b j
  free : ¬Bill Z T E s K

/-- The list can depend on the scan. It must work for a simultaneous
choice of sites from all intervals. -/
def Provides (F : Journey d) (M s K : ℕ) :=
  ∃ t : List (Site d), t.length ≤ M ∧ (∀ Y ∈ t, Y.Ready M) ∧
  ∀ {J : Type} (Y : J → Site d) (H S : ℕ), ContainsSites Y t →
    s ≤ S → S ≤ H → H ≤ K →
    ∃ l r, ∃ Z : Panel d l r, ∃ T E, Clear F Y s H S K Z T E

def size (L M : ℕ) := L + M + L*M

def CommonCall : Prop :=
  ∃ a, ∀ {d h : ℕ} {I : Type} [Fintype I] (A : Head.Series d h)
    (F : I → Journey d) (L M : ℕ), Gaps A F L →
    let s := size L M
    let K := elementary a s
    (∀ i, Provides (A.slot i) M s K) → A.chain.Closed K

end
end VASS.Ordinary.Raw.Terminal.Mixed
