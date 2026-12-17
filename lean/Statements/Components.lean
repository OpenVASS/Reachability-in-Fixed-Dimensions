import Statements.GroupProduct

/-! Split an arbitrary run into its component visits and the intervening
edges. Each visit keeps every internal edge, with duplicates removed.
The chosen route may start or end with a visit of length zero. -/

namespace VASS.Ordinary

variable {d : ℕ}

def Journey.instanceOf (J : Journey d) : Instance d :=
  ⟨J.start,J.finish,J.graph⟩

structure Slot (G : List (Arc d)) (J : Journey d) : Prop where
  run : Run J.graph J.start J.word J.finish
  strong : J.instanceOf.stronglyConnected
  sub : J.graph ⊆ G
  nodup : J.graph.Nodup
  full : ∀ a ∈ G, SameComponent G J.start.pc a.src →
    SameComponent G J.start.pc a.dst → a ∈ J.graph

/-- The physical markings at both ends of every bridge match exactly. -/
inductive Itinerary : List (Journey d) → List (Arc d) →
    Config d → List (Arc d) → Config d → Prop
  | last (J : Journey d) : Itinerary [J] [] J.start J.word J.finish
  | step {J : Journey d} {js bs a x w y} : Arc.Fires a J.finish x → Itinerary js bs x w y →
    Itinerary (J::js) (a::bs) J.start (J.word ++ a::w) y

structure ComponentRoute (G : List (Arc d)) (x : Config d) (w : List (Arc d)) (y : Config d)
    (js : List (Journey d)) (bs : List (Arc d)) : Prop where
  itinerary : Itinerary js bs x w y
  slots : ∀ J ∈ js, Slot G J
  bridges : bs ⊆ G
  separates : ∀ a ∈ bs, ¬ReachControl G a.dst a.src
  distinct : bs.Nodup
  length : js.length = bs.length + 1
  count : js.length ≤ G.length + 1

def ComponentSplit : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (x : Config d) (w : List (Arc d)) (y : Config d),
    Run G x w y → ∃ js bs, ComponentRoute G x w y js bs

/-- Changing visit words and port markings is allowed, subject to the
new runs, the fixed graphs and bridges, and the two outside endpoints. -/
def ComponentAssembly : Prop :=
  ∀ {d : ℕ} {G : List (Arc d)} {x y : Config d} {w u bs : List (Arc d)}
    {js ks : List (Journey d)}, ComponentRoute G x w y js bs →
    List.Forall₂ (fun J K => J.graph = K.graph) js ks →
    Itinerary ks bs x u y → (∀ K ∈ ks, Run K.graph K.start K.word K.finish) →
    Run G x u y ∧ u.length = (ks.map (fun K => K.word.length)).sum + bs.length

def Embedded (G : List (Arc d)) (Q : ℕ) (J : Journey d) :=
  J.graph.map (Store.project Q) ⊆ G ∧
  (J.graph.map (Store.project Q)).Nodup ∧ J.graph.length ≤ G.length ∧
  ∃ inverse : ℕ → ℕ, ∀ p, J.instanceOf.control p → inverse (Store.control Q p) = p

/-- A weak sign guarantees small individual graphs in the product
route, regardless of the size of the stored reading. -/
def StoredComponents : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (x : Config d) (w : List (Arc d)) (y : Config d)
    (f : Row d) (Q : ℕ),
    Run G x w y → CycleNonnegative G f → Store.InBox G f Q x w →
    ∃ u js bs, u.map (Store.project Q) = w ∧
      ComponentRoute (Store.product G f Q) (Store.liftConfig f Q x) u
        (Store.liftConfig f Q y) js bs ∧
      js.length ≤ G.length * Store.width Q + 1 ∧
      (∀ J ∈ js, Embedded G Q J) ∧
      ∀ v, Run (Store.product G f Q) (Store.liftConfig f Q x) v (Store.liftConfig f Q y) →
        Run G x (v.map (Store.project Q)) y

end VASS.Ordinary
