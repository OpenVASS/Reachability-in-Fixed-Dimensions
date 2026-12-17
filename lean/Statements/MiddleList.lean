import Statements.SupportedMiddle
import Statements.CentralPaths

/-! Realizing the central visits of CT on the old path. The cap P
on each individual visit is separate from the length of the route.
A single strong graph can instead be kept intact. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


structure Track (d l : ℕ) where
  visit : Fin l → Journey d
  point : Fin (l+1) → Config d
  bridge : Fin l → List (Arc d)

variable {l r P D : ℕ} {A : Middle d} {T : Track d l} {C : Spine d l r}

def Track.step (T : Track d l) (k : Fin l) :=
  (T.visit k).word ++ T.bridge k

def Track.history (T : Track d l) : History d l :=
  ⟨T.visit,fun k => (T.point k).stock⟩

structure Track.Realizes (T : Track d l) (G : List (Arc d)) (x : Config d)
    (w : List (Arc d)) (y : Config d) (H : Space d) (P : ℕ) : Prop where
  pos : 0 < l
  itinerary : ∃ bs, Itinerary (List.ofFn T.visit) bs x w y ∧ bs ⊆ G
  first : T.point 0 = x
  last : T.point (Fin.last l) = y
  start : ∀ k, (T.visit k).start = T.point k.castSucc
  run : ∀ k, Run (T.visit k).graph (T.visit k).start (T.visit k).word (T.visit k).finish
  strong : ∀ k, (T.visit k).instanceOf.stronglyConnected
  sub : ∀ k, (T.visit k).graph ⊆ G
  length : ∀ k, (T.visit k).graph.length ≤ P
  updates : ∀ k, BoundUpdates (T.visit k).graph P
  cross : ∀ k, Run G (T.visit k).finish (T.bridge k) (T.point k.succ)
  short : ∀ k, (T.bridge k).length ≤ 1
  space : jointSpace T.visit = H

def MiddleList : Prop :=
  ∀ {d : ℕ} (F : Journey d) (A : Middle d) (H : Space d) (L : ℕ),
    Used F L → CoreData F A H L → cycleSpace F.graph ≤ H →
    cycleSpace A.core.graph = H → A.middle ≠ [] →
    (∀ P, LocalBound F P → ∃ l, ∃ T : Track d l, l ≤ L+1 ∧
      T.Realizes F.graph A.first A.middle A.last H P) ∧
    (F.instanceOf.stronglyConnected → ∃ T : Track d 1,
      T.Realizes F.graph A.first A.middle A.last H L)

end VASS.Ordinary.Raw.Terminal
