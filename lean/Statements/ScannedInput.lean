import Statements.SideProposal

/-! Choosing the sites of a scanned panel before the common gap.
The period only uses the local graph bound P. The ceiling of
the old scan enters the design error E, outside the site budget. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d l r P D U L M X h B E N : ℕ} {G w : List (Arc d)} {x y : Config d}
  {F : Journey d} {H : Space d} {J W V : Finset (Fin d)}
  {A : Middle d} {T : Track d l} {C : Spine d l r}
  {c : ℕ → Row d} {t : List (Site d)} {m n : List (MovementPlan d)}
  {u : List (Slice d)} {α : Stock d}

structure ScanOffer (F : Journey d) (H : Space d) (J W V : Finset (Fin d))
    (T : Track d l) (P M h E : ℕ) (t : List (Site d)) (D : ℕ)
    (C : Spine d l r) (c : ℕ → Row d) : Prop where
  count : t.length ≤ M
  ready : ∀ Y ∈ t, Y.Ready M
  span : C.space = H
  graph : C.graph = fun k => (T.visit k).graph
  small : Fits (P*P) C.matrix
  positive : 0 < D
  period : D ≤ minorSize d (P*P)
  panel : ∀ {I : Type} (R : I → Site d) (s H' S : ℕ),
    M ≤ s → s ≤ S → H' ≤ h → ContainsSites R t →
    ∃ u v,
    let Z := Panel.mk F C J c D (.scanned W V u v)
    Z.Proposed R s H' S ∧ Z.Original T.history s E

def HasScan (F : Journey d) (H : Space d) (J W V : Finset (Fin d))
    (T : Track d l) (P M h E : ℕ) :=
  ∃ t r D, ∃ C : Spine d l r, ∃ c, ScanOffer F H J W V T P M h E t D C c

def ScannedInput : Prop :=
  ∃ a, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P X h U B N : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V X h U → T.Realizes F.graph A.first A.middle A.last H P →
    (∃ m, SideStock F.graph J F.start A.first A.left L B N m) →
    (∃ n, SideStock (back F.graph) J F.finish A.last A.right L B N n) →
    HasScan F H J W V T P (elementary a (L+X+B)) h (L+N)

def EasyParts (H : Space d) (J : Finset (Fin d)) (s : List (Chunk d)) :=
  ∀ C ∈ s, Compressible (silentSpace H C.waiting) (J \ C.waiting)

def ScannedLines : Prop :=
  ∃ a b, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P X h U : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V X h U → T.Realizes F.graph A.first A.middle A.last H P →
    EasyParts H J A.left → EasyParts H J A.right →
    HasScan F H J W V T P (elementary a (L+X)) h (elementary b (L+U))

end VASS.Ordinary.Raw.Terminal
