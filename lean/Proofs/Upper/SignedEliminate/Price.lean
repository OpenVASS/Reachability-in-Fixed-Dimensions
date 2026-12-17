import Statements.SignedEliminate
import Proofs.Upper.Graph.Prices
import Statements.StoredInstance

/-! A weak price supplies the signed box when the initial reading
covers the most a simple control path can consume. -/

namespace VASS.Ordinary

open Eliminate

theorem CycleNonnegative.signedBox {d M B : ℕ} {A : Instance d}
    {f : Row d} {w : List (Arc d)}
    (h : CycleNonnegative A.graph f) (hw : Run A.graph A.source w A.target)
    (hm : ∀ a ∈ A.graph, (pairing f a.change).natAbs ≤ M)
    (hs : ((A.graph.length * M : ℕ) : ℤ) ≤ Linear.read f A.source.stock)
    (hb : Store.capacity A f M ≤ B) :
    SignedBox A.graph f B A.source w := by
  rintro u v y rfl hu
  have hl := h.loss hu.walk hm
  have he := hu.cost_eq f
  exact ⟨by omega, (h.box hw hm u v y rfl hu).trans hb⟩

theorem odd_signed_shallow_of_price {c d M : ℕ} {A : Instance d}
    {i : Fin d} {f : Row d} (hd : 7 ≤ d) (ho : d % 2 = 1)
    (hp : DropPrice f i) (h : CycleNonnegative A.graph f)
    (hm : ∀ a ∈ A.graph, (pairing f a.change).natAbs ≤ M)
    (hs : ((A.graph.length * M : ℕ) : ℤ) ≤ Linear.read f A.source.stock)
    (hb : Store.capacity A f M ≤ elementary c A.size) :
    oddSignedShallow c d A :=
  ⟨hd, ho, fun ⟨w,hw⟩ => ⟨i, f, w, hp, hw, h.signedBox hw hm hs hb⟩⟩

end VASS.Ordinary
