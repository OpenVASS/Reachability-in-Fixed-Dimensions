import Statements.ReservedInheritance

/-! Intersection of a visit cone with an outside pool. The
result uses one common alphabet width for the whole word. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Outer Retain

def LetterMeet : Prop :=
  ∃ c, ∀ d P B, ∃ M, P+visitCap d P P ≤ M ∧ M ≤ elementary c (d+P+B) ∧
    ∀ (I : Letter d P) (J : Letter d B), ∃ K : Letter d M,
      ∀ x, K.admits x ↔ I.admits x ∧ J.admits x

def Subcones {d M B : ℕ} (J : Letter d B) (cs : List (Visit d M)) :=
  ∀ F ∈ cs, ∀ x, F.letter.admits x → J.admits x

def MeetWord : Prop :=
  ∃ c, ∀ {d a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (Z : Reservation d)
    (cs : List (Visit d P)), Visits G A a (b+1) cs → PoolsAt G A cs → Z.Includes G A a b →
    ∃ M ≤ elementary c (d+P+Z.width), ∃ ds : List (Visit d M),
      Visits G A a (b+1) ds ∧ PoolsAt G A ds ∧ Subcones Z.cone ds ∧
      ds.length = cs.length ∧ moves ds = moves cs

end VASS.Ordinary.Raw.Terminal.Redemption
