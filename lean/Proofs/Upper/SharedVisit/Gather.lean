import Statements.SharedVisit
import Proofs.Upper.SharedVisit.Scale
import Proofs.Upper.StockService.Split

/-! Put the selected pieces back in chronological order. The next request
uses the nominal stock at the old cut. Both the buffer and the fractional
grants add, independently of which coordinates were retained. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q f g u v r s t : List (Stock d)} {α β δ ε : ℝ}

theorem gather (hβ : 0 ≤ β) (ho : OfferedList G A a b p) (hp : Ledger.Paid D x p)
    (he : Eases D x p n) (ht : Takes G A H D C M h N β ε a b p) :
    ∃ w u v c α, AtPeaks G A M h a b w ∧ w.length ≤ n*N ∧
      Clients H D x p (w.map Site.move) c α u v ∧ (∀ l ∈ D, c l ≤ n*ε) ∧
      Budget C.letter (scaled (n*β) C.moves) u ∧ ∀ z ∈ v, C.letter.admits z := by
  induction he generalizing a with
  | nil =>
    cases ho with
    | nil hab =>
      exact ⟨[],[],[],0,0,.nil hab,Nat.zero_le _,.nil _ (fun _ hi => hp.start hi),
        by simp,by simpa using empty_grant C.letter C.moves,by simp⟩
  | @cons x p q n R hu hr hf hx _ ih =>
    obtain ⟨j,ha,hb,hp',hq'⟩ := Outer.offered_split ho
    obtain ⟨w,f,g,r,s,hw,hn,h₁,h₂,h₃,h₄,h₅⟩ :=
      ht a j R x p le_rfl ha hb hr hu (List.prefix_append _ _).subset hp' hf hx
    obtain ⟨w',u,v,c,α,hw',hn',hc,hc',hu,hv⟩ := ih hq' hp.last (by
      intro k l T y m hi hj hl hT hm hsub
      exact ht k l T y m (ha.trans hi) hj hl hT hm (hsub.trans (List.suffix_append _ _).subset))
    refine ⟨w++w',(f++r)++u,(g++s)++v,reserveCost D R r s+c,
      travel Finset.univ r + travel Finset.univ s + α,hw.append hw',?_,?_,?_,?_,?_⟩
    · rw [List.length_append,Nat.succ_mul,Nat.add_comm (n*N) N]
      exact Nat.add_le_add hn hn'
    · rw [List.map_append]
      exact .cons h₁ h₂ hf hc
    · intro l hl
      rw [Pi.add_apply,Nat.cast_succ,add_mul,one_mul,add_comm (_ * ε)]
      exact add_le_add (h₃ l hl) (hc' l hl)
    · rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * β)]
      exact add_grants hβ (mul_nonneg (Nat.cast_nonneg _) hβ) h₄ hu
    intro z hz
    exact (List.mem_append.mp hz).elim (h₅ z) (hv z)

end VASS.Ordinary.Raw.Terminal.Redemption
