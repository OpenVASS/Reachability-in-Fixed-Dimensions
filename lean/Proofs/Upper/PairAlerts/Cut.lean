import Statements.PairAlerts
import Proofs.Upper.PairSpare.Actual
import Proofs.Upper.PaidVisits.Failure

/-! The remaining word starts at a genuine visit boundary. Positions
of exceptional pieces are stable under adjoining earlier visits. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n t p q k : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {D : Finset (Fin d)} {x y c : Stock d} {μ R : ℕ → ℕ}
  {cs ds us vs es : List (Visit d P)} {Ω Ω' : Finset (Letter d P)}

theorem spare_prefix (h : SpareWord H D t N x (us++vs)) : SpareWord H D t N x us := by
  intro es C ds he
  exact h es C (ds++vs) (by simp [he])

theorem spare_tail (h : SpareWord H D t N x (us++vs)) :
    SpareWord H D t N (x+(moves us).sum) vs := by
  intro es C ds he
  have hh := h (us++es) C ds (by simp [he])
  rwa [moves_append,List.sum_append,← add_assoc] at hh

theorem last_letter (hf : Greedy.Full Visit.letter Ω (C::vs))
    (hs : Ω' ⊂ Ω) (hv : Greedy.Uses Visit.letter Ω' vs) :
    ∀ V ∈ vs, V.letter ≠ C.letter := by
  intro V hm he
  apply hs.2
  intro I hi
  obtain ⟨W,hw,rfl⟩ := hf I hi
  rcases List.mem_cons.mp hw with rfl|hh
  · rw [← he]
    exact hv V hm
  exact hv W hh

theorem RaisedFailure.widen (h : RaisedFailure G A H D t L x cs b μ R p q k Ω')
    (hs : Ω' ⊆ Ω) : RaisedFailure G A H D t L x cs b μ R p q k Ω := by
  obtain ⟨es,us,C,vs,U,i,j,hc,hu,h₀⟩ := h
  exact ⟨es,us,C,vs,U,i,j,hc,hu.trans hs,h₀⟩

theorem RaisedFailure.before
    (h : RaisedFailure G A H D t L (x+(moves ds).sum) cs b μ R p q k Ω) :
    RaisedFailure G A H D t L x (ds++cs) b μ R p q k Ω := by
  obtain ⟨es,us,C,vs,U,i,j,hc,hu,hv,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  refine ⟨ds++es,us,C,vs,U,i,j,by simp [hc],hu,hv,h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
  rwa [moves_append,List.sum_append,← add_assoc]

theorem RaisedFailure.alerts (h : RaisedFailure G A H D t L x cs b μ R p q k Ω) :
    Alerts H D t L 0 x cs := by
  obtain ⟨es,us,C,vs,U,i,j,hc,_,_,_,_,_,_,_,_,⟨ds,V,fs,he,hh⟩,_⟩ := h
  refine ⟨es++ds,V,fs++C::vs,by simp [hc,he],?_⟩
  rwa [moves_append,List.sum_append,← add_assoc]

end VASS.Ordinary.Raw.Terminal.Redemption
