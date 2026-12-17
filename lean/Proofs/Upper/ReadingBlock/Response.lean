import Proofs.Upper.ReadingBlock.Reserve
import Proofs.Upper.VisitReadings.Theorem
import Proofs.Upper.FaceCut.Final

/-! The only remaining trial has a strictly smaller low projection and a mixed residual with no place for its net movement. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

theorem OnTrial.respond
    (h : OnTrial P G C H T L M A s) (hg : cycleSpace G ≤ H)
    (hr : rankOn (silentSpace H C.waiting) T = 3)
    (hn : 0 < T.card) (hs : Monotone s)
    (test : VisitTest G C P μ) (hm : Monotone R)
    (small : SmallRequest P G C H T L μ R p q e)
    (hi : p ≤ i) (hi' : i ≤ q)
    (solve : OnUnplaced P G C H T L M A (s 0) μ R p i e)
    (hv : Visits G C a b (cs++(W::ds)++es++vs))
    (hy : Y0 (silentSpace H C.waiting) T L M A (s 0) x (cs++(W::ds)++es++vs))
    (hpool : PoolsAt G C (cs++(W::ds)++es++vs))
    (hp : Ledger.Paid T x (moves (cs++(W::ds)++es++vs)))
    (ha : AllRaised G C (R i) W.last)
    (hw : SupportWord (silentSpace H C.waiting) T S (s 0) s T.card x cs (W::ds) es vs) :
    Ask G C T x a b (cs++(W::ds)++es++vs) μ R p i e := by
  obtain ⟨k,h₃,h₄⟩ := hv.divide
  obtain ⟨j,h₂,he⟩ := h₃.divide
  obtain ⟨l,h₁,hd⟩ := h₂.divide
  have heq := hd.bounds.1
  subst l
  obtain ⟨Ω,r,J,hr',hJ,hu,hd',he',hv',hl,hm',hj,hk,hc,hf⟩ := hw
  have hΩ : Ω.Nonempty := ⟨_,hu W (by simp)⟩
  have ht : Trial G C H T S J a b W.first j k x cs (W::ds) es vs Ω
      (s 0) (s r) (s (r+1)) :=
    ⟨h₁,hd,he,h₄,hu,hd',he',hv',hl,hm',hj,hk,hJ,hc,hf⟩
  obtain ⟨fs,m,t,g,hb⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr' hy hp ht
  rcases ht.locate hb hg hn hΩ with hset|hno
  · exact ht.reserve hb hr hy hset test hm hi hi' ha small
  exact solve a b j k x cs W ds es vs Ω (s r) (s (r+1)) S J fs m t g
    (hs (Nat.zero_le _)) (hs (Nat.le_succ _)) hy hpool hp ha ht hno

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
