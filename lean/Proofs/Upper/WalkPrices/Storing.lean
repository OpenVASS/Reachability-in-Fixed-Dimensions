import Proofs.Upper.WalkPrices.Drop
import Proofs.Upper.Graph.Product

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered

variable {d c D L V E : ℕ} {G w : List (Arc d)} {H : Submodule ℝ (Stock d)}
    {A : Fin c → Row d} {p : ℕ}

variable {s N q : ℕ} {P : Interval d s c} {f : Fin s → Row d} {k : Fin s}
    {W : Journey d} {b : Stock d}

theorem Old.store (h : W.Old (P.column k) (P.stock k) b D L V E)
    (hd : 0 < D) (he : Erased W.graph W.word (P.gain k))
    (hm : ∀ a, liftRow (P.column k a) ∈ P.space)
    (hr : Report P f N (q : ℝ)) :
    W.Stored P.space (f k) (visitBox d N V E q W.graph.length) := by
  obtain ⟨hs,hb⟩ := price_visit _ _ _ _ k _ _ _ _ V D E q hr h.run h.updates hd
    h.cover he h.entry le_rfl
  refine ⟨hs,hb,((Store.product_correct _ _ _ _ _ _).mp ⟨h.run,hb⟩).2,
    silent P.space (f k),silent_lt (hr.active k),fun _ hv => hv.2,?_⟩
  intro G hg p u hu
  exact product_mem h.cover hd hm hg hu

theorem cap_cast (d s D M R E : ℕ) :
    Family.nominalCap d s D M (R : ℝ) (E : ℝ) = (priceCap d s D M R E : ℝ) := by
  simp [Family.nominalCap,priceCap]

end VASS.Ordinary.Journey
