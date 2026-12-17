import Statements.SelectionStore
import Proofs.Upper.SelectionRank.Theorem
import Proofs.Upper.ReleaseCuts.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r k X Y : ℕ} {G w u v t : List (Arc d)}
    {W U S : Finset (Fin d)} {x : Row d} {H : Space d} {P : Portion d} {ps : List (Portion d)}

theorem Portion.Valid.rank_drop (h : P.Valid G B) (hu : P.keep ⊂ P.guard) :
    rankOn (cycleSpace G) P.keep < rankOn (cycleSpace G) P.guard := by
  have hs : silentSpace (cycleSpace G) P.guard < silentSpace (cycleSpace G) P.keep := by
    refine ⟨fun _ hz => ⟨hz.1,fun i hi => hz.2 i (h.subset hi)⟩,?_⟩
    intro hle
    obtain ⟨i,hi,hi'⟩ := Finset.exists_of_ssubset hu
    have hz : liftRow (effect P.pump) ∈ silentSpace (cycleSpace G) P.keep :=
      ⟨closed_space h.loop,fun j hj => by simp [liftRow,h.flat j hj]⟩
    have he := (hle hz).2 i hi
    have hp := h.gain i (Finset.mem_sdiff.mpr ⟨hi,hi'⟩)
    exact hp.ne' (by exact_mod_cast (show (effect P.pump i : ℝ) = 0 from he))
  have := dim_lt hs
  have := rank_sum (cycleSpace G) P.keep
  have := rank_sum (cycleSpace G) P.guard
  omega

theorem WithinCuts.grow (h : WithinCuts G W p q x w B) (hle : B ≤ X) :
    WithinCuts G W p q x w X := by
  obtain ⟨U,ps,hp,hc,hs,hb⟩ := h
  exact ⟨U,ps,hp.grow hle,hc,hs,hb.mono (Finset.Subset.refl _) hle⟩

theorem WithinCuts.last (hw : Walk G p w q) (hx : Legal W x w) (hb : Travel.Below W x w B) :
    WithinCuts G W p q x w B := by
  have h := Portion.last hw hx hb
  refine ⟨W,[⟨p,q,x,w,W,W,[]⟩],?_,by simp [Nat.add_comm],Finset.Subset.refl _,hb⟩
  simpa using Portions.cons h (.nil ..)

end VASS.Ordinary.Raw.Terminal
