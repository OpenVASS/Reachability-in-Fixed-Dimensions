import Proofs.Upper.PairSpare.Theorem

/-! Recover both cuts, the old entry, and an interior pool from a
certificate. At full positive allowance only fast growth can remain. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n t : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R T : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

theorem Alerts.locate (h : Alerts H D t L α x cs) (hv : Visits G A a b cs)
    (hp : PoolsAt G A cs) :
    ∃ us C vs u q v i j, cs = us++C::vs ∧ C.moves = u++q++v ∧
      C.first ≤ i ∧ i ≤ j ∧ j ≤ C.last ∧
      let E : Visit d P := ⟨i,j,C.letter,q⟩
      E.Valid G A ∧ PoolAt G A E ∧
      Obstruction H D C.letter t L α (x+(moves us).sum+u.sum) q := by
  obtain ⟨us,C,vs,hc,u,q,v,he,hh⟩ := h
  have hm : C ∈ cs := by simp [hc]
  have hC := (hv.mem hm).2.2
  have ho := hC.source
  rw [he] at ho
  obtain ⟨j,_,hj,hj',_⟩ := offered_split ho
  obtain ⟨i,hi,hij,_,hq⟩ := offered_split hj'
  have ht := (hp C hm).crop hC hi hij hj hq
  exact ⟨us,C,vs,u,q,v,i,j,hc,he,hi,hij,hj,ht.1,ht.2,hh⟩

theorem Obstruction.growth (h : Obstruction H D I t L 1 x p) :
    ∃ R T, R ⊂ D ∧ T ⊆ R ∧ rankOn H R = 2 ∧ T.card = 2 ∧ Sufficient H T R ∧
      x ∈ H ∧ p ≠ [] ∧ (∀ z ∈ p, z ∈ H) ∧ Ledger.Paid D x p ∧ FreeOrder (D \ R) x p ∧
      (∀ i ∈ D \ R, t * travel D p ≤ x i) ∧ (∀ i ∈ R, x i < t * travel D p) ∧
      L * mass T x < mass T (x+p.sum) := by
  obtain ⟨R,T,hR,hT,hr,ht,hs,hx,hn,hm,hp,hf,ho,hb,hg⟩ := h
  exact ⟨R,T,hR,hT,hr,ht,hs,hx,hn,hm,hf.restore (.refl _) hp,hf,ho,hb,
    hg.resolve_right no_excess⟩

theorem Obstruction.signed (h : Obstruction H D I t L 0 x p) :
    ∃ R T, R ⊂ D ∧ T ⊆ R ∧ rankOn H R = 2 ∧ T.card = 2 ∧ Sufficient H T R ∧
      (L * mass T x < mass T (x+p.sum) ∨
        ∃ v, I.admits v ∧ (∃ u, Preserves p (u++[v])) ∧ (∀ i ∈ R, v i ≤ 0) ∧
          ∃ i ∈ D \ R, 0 < v i) := by
  obtain ⟨R,T,hR,hT,hr,ht,hs,_,_,_,_,_,_,_,hg⟩ := h
  refine ⟨R,T,hR,hT,hr,ht,hs,hg.imp_right ?_⟩
  rintro ⟨v,hv,hb,hc,i,hi,he⟩
  exact ⟨v,hv,hb,hc,i,hi,by linarith only [he]⟩

end VASS.Ordinary.Raw.Terminal.Redemption
