import Proofs.Upper.Joint.Local
import Proofs.Upper.Joint.Bridge
import Proofs.Upper.Joint.Join

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

namespace Local

variable {P : Sheet d} {n : Fin P.count → ℕ}


theorem valid (hb : 0 < B) (hd : d ≤ B) (h : P.Describes J B T)
    (he : P.Equations J.start.stock J.finish.stock n)
    (hm : P.Requested J.start.stock J.finish.stock n T) :
    (code P J.start.stock J.finish.stock n).Valid (visit J) B T := by
  obtain ⟨h₁,_,h₃,h₄,h₅⟩ := h.size
  refine ⟨?_,?_,matrix_fits hb h.size,?_,rfl,rfl,?_⟩
  · change Fintype.card (Vars P) ≤ _
    simp only [Vars,Fintype.card_sum,Fintype.card_fin,size,mul_one]
    omega
  · change Fintype.card (Rows d) + d ≤ _
    simp only [Rows,Fintype.card_sum,Fintype.card_fin,size,mul_one]
    omega
  · intro j
    dsimp only [code]
    rw [exact_data he]
    rcases j with i|i|i
    · rw [rhs,Int.natAbs_natCast];exact h₄ i
    · rw [rhs,Int.natAbs_natCast];exact h₅ i
    · exact h₃ i
  · intro v t ht hs hv hg
    have hm' : P.Requested (left v) (right v) (counts v) (t*B) :=
      ⟨fun i hi => hg (.inl (.inl i)) (hm.1 i hi),
        fun i hi => hg (.inr (.inl (.inl i))) (hm.2.1 i hi),
        fun i => hg (.inr (.inr i)) (hm.2.2 i)⟩
    rw [size,mul_one]
    exact h.restore _ _ _ _ ht (extract he hs) hm' (fun i => hv (.inr (.inr i)))

end Local

theorem encode (hb : 0 < B) (hd : d ≤ B) (h : Admits B T s) :
    ∃ M : Model d, M.Valid s B T := by
  classical
  induction s with
  | visit J =>
    obtain ⟨P,hP⟩ := h
    obtain ⟨n,he,hm⟩ := hP.holds
    exact ⟨_,Local.valid hb hd hP he hm⟩
  | bridge => exact ⟨_,edge_valid hb hd h⟩
  | join s r ih jh =>
    obtain ⟨he,h,g⟩ := h
    obtain ⟨M,hM⟩ := ih h
    obtain ⟨N,hN⟩ := jh g
    exact ⟨_,Model.combine hM hN he hb⟩

end VASS.Ordinary.Raw.Chain
