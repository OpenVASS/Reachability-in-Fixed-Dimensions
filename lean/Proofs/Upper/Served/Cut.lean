import Statements.Served
import Proofs.Upper.VisitRule.Floors

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}


namespace Served

theorem control (hw : Walk J.graph p w q) (hp : J.instanceOf.control p) :
    J.instanceOf.control q := by
  induction hw with
  | nil => exact hp
  | cons ha _ ih => exact ih (.inr (.inr ⟨_,ha,.inr rfl⟩))

theorem cut (h : Served L J)
    (hu : Run J.graph J.start u x) (hv : Run J.graph x v y)
    (hw : Run J.graph y w J.finish) : Served L ⟨J.graph,v,x,y⟩ := by
  have hx := control (J := J) hu.walk (.inl rfl)
  have hy := control (J := J) hv.walk hx
  have sub (p : ℕ) (hp : (Journey.mk J.graph v x y).instanceOf.control p) :
      J.instanceOf.control p := by
    rcases hp with rfl | rfl | hp
    · exact hx
    · exact hy
    · exact .inr (.inr hp)
  refine ⟨h.length,h.updates,fun p q hp hq => h.strong p q (sub _ hp) (sub _ hq),hv,?_⟩
  intro i hi
  obtain ⟨ha,hb⟩ := h.paid i hi
  exact ⟨ha.next hu,hb.next hw.reverse⟩

theorem first (h : Served L ⟨G,w,x,z⟩) (hu : Run G x u y)
    (hv : Run G y v z) : Served L ⟨G,u,x,y⟩ :=
  h.cut (.nil _) hu hv

theorem last (h : Served L ⟨G,w,x,z⟩) (hu : Run G x u y)
    (hv : Run G y v z) : Served L ⟨G,v,y,z⟩ :=
  h.cut hu hv (.nil _)

end Served

theorem served_cut : ServedCut := fun _ _ h _ _ _ _ _ => h.cut

end VASS.Ordinary.Raw
