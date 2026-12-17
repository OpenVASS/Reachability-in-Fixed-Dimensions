import Proofs.Upper.PositionLots.Native

/-! Every additional variable is represented by a single loop with
zero stock change and the specified observation column. This keeps
the price theorem independent of the set of variable labels. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}

variable [Fintype K] [Fintype I]

theorem Table.column (ht : Table E k h D A W V Y b) (hc : c ∈ b) :
    (columnLot K d c).Valid h k E.edge E.size (sites Y) ∧
    (columnLot K d c).item.Limited
      (weight (Fintype.card (K × Fin d)) (Fintype.card I) E.edge) := by
  let Q : Query d Empty := ⟨[unitArc d],∅,⟨0,0⟩,[unitArc d],Empty.elim⟩
  have hq : Q.Ready E.edge := by
    refine ⟨ht.sized.edge,?_,(fun j => nomatch j),⟨⟨?_,?_,?_⟩,fun j => nomatch j⟩⟩
    · simp [Q,BoundUpdates,unitArc]
    · exact Walk.single (List.mem_singleton_self _)
    · simp [Legal,Q]
    simp [Restores,Q]
  have hm : Q.Small E.size := by simp [Query.Small,Q,Band.size]
  let f : (K × Fin d) ⊕ I → Arc d → ℤ :=
    Sum.elim (fun _ _ => 0) (fun j _ => c j)
  have hf : Limited Q.graph f E.edge := by
    rintro (i|j) _ _
    · simp [f]
    exact ht.extra.bounded _ hc j
  exact ⟨lot_valid ht.horizon hq hm (by simp) hf (fun _ _ => rfl),lot_limited 0 hq hf⟩

theorem Table.valid (ht : Table E k h D A W V Y b) (u : Index h Y b) :
    (lots h D Y b u).Valid h k E.edge E.size (sites Y) ∧
    (lots h D Y b u).item.Limited
      (weight (Fintype.card (K × Fin d)) (Fintype.card I) E.edge) := by
  rcases u with ⟨a,t,u⟩|u
  · exact ht.native t.isLt (offered _ u)
  exact ht.column (List.get_mem _ _)

theorem position_lots : PositionLots := by
  intro d I K U _ _ E k h D A W V Y b ht
  exact ht.valid

end VASS.Ordinary.Travel.Pricing.Tiles
