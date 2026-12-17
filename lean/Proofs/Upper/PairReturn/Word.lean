import Proofs.Upper.PairReturn.Pieces
import Proofs.Upper.RetainStock.Pay

/-! One residual per visit suffices. Its positive part is bounded by the
sum of the allowances on that visit. This keeps the alphabet of the
outstanding payments unchanged. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s t : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

theorem PairWord.nonneg (ht : PairWord H D L N x cs c) : ∀ l ∈ D, 0 ≤ c l := by
  induction ht with
  | nil => exact fun _ _ => le_rfl
  | cons _ hp _ ih => exact fun l hl => add_nonneg (hp.nonneg l hl) (ih l hl)

theorem add_payment {z : Stock d} {l : Fin d}
    (hz : z l ≤ c l) (hc : 0 ≤ c l) (hb : expense r l + r.sum l ≤ 2*y l) :
    expense (z::r) l + (z::r).sum l ≤ 2*(c+y) l := by
  simp only [expense_cons,List.sum_cons,Pi.add_apply,Selection.variation]
  rcases le_total 0 (z l) with h|h
  · rw [abs_of_nonneg h]
    linarith only [hz,hb]
  rw [abs_of_nonpos h]
  linarith only [hc,hb]

theorem PairWord.pick
    (ht : PairWord (silentSpace H A.waiting) D L N x cs c)
    (hk : 1 ≤ K) (hl : G.length ≤ M) (hv : BoundUpdates G M)
    (hg : cycleSpace G ≤ H) (hz : ∃ z ∈ silentSpace H A.waiting, Available D z)
    (hr : ∀ T ⊆ D, T.card = 2 → Retention G A P T K)
    (hc : Visits G A a b cs) (ha : PoolsAt G A cs)
    (hp : Ledger.Paid D x (moves cs)) (hn : N * pairCost d K L ≤ M) :
    ∃ w us r, AtPeaks G A M h a b w ∧ w.length ≤ cs.length*M ∧
      w.map Site.move = moves us ∧ Changes ∅ cs us r ∧ Ledger.Paid D (x+c) (moves us) ∧
      ∀ l ∈ D, expense r l + r.sum l ≤ 2*c l := by
  induction ht generalizing a with
  | nil =>
    cases hc
    exact ⟨[],[],[],.nil le_rfl,Nat.zero_le _,rfl,.nil,by simpa using hp,by simp⟩
  | @cons x C n c cs y hN ht ht' ih =>
    cases hc with
    | cons hC hcs =>
      rw [moves_cons] at hp
      obtain ⟨w,hw,hw',hb,hp',he⟩ := ht.pick (h := h) hk hl hv hg hz hr hC
        (ha _ List.mem_cons_self) le_rfl le_rfl hC.source hp.first
      obtain ⟨w',us,r,hw₁,hw₂,hm,hg',hq,hb'⟩ := ih hcs ha.drop hp.last
      refine ⟨w++w',Retain.replace C (w.map Site.move)::us,
        (C.moves.sum-(w.map Site.move).sum)::r,
        (hw.sub le_rfl (Nat.le_succ _)).append hw₁,?_,?_,?_,?_,?_⟩
      · rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (cs.length*M)]
        exact Nat.add_le_add (hw'.trans ((Nat.mul_le_mul_right _ hN).trans hn)) hw₂
      · rw [List.map_append,hm]
        rfl
      · exact hg'.cons hb (by simp)
      · exact paid_join ht'.nonneg he hp' hq
      intro l h
      exact add_payment (he l h) (ht.nonneg l h) (hb' l h)

end VASS.Ordinary.Raw.Terminal.Redemption
