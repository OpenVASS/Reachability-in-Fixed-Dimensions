import Statements.Strip

/-! The mixed-coordinate alternative of the ordinary slot lemma.
The bound on the number of visits is independent of the stored
capacity. At the next rank all inactive coordinates have floors,
including on unused edges of the chosen components. -/

namespace VASS.Ordinary.Raw

variable {d : ℕ}

def BothSigns (G : List (Arc d)) (i : Fin d) :=
  (∃ u, SimpleCycle G u ∧ 0 < effect u i) ∧
  (∃ v, SimpleCycle G v ∧ effect v i < 0)

def Paid (J : Journey d) :=
  ∀ i, (∀ c, SimpleCycle J.graph c → effect c i = 0) →
    Floor J.graph J.start i ∧ Floor (back J.graph) J.finish i

def PreparedRoute (J K : Journey d) (L M B : ℕ) :=
  Reduced J K L M ∧ ∃ js bs, ComponentRoute K.graph K.start K.word K.finish js bs ∧
    js.length ≤ B ∧ ∀ A ∈ js, cycleRank J.graph ≤ cycleRank A.graph+1 → Paid A

def MixedRoute : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (i : Fin d) (L B : ℕ),
    d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
    J.instanceOf.stronglyConnected → Run J.graph J.start J.word J.finish →
    Paid J → BothSigns J.graph i → Limited J.graph J.start J.word i B →
    let M := elementary c L
    ∃ K, PreparedRoute J K L ((B+1)*M) M

end VASS.Ordinary.Raw
