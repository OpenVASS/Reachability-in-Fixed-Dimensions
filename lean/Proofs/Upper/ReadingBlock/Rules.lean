import Proofs.Upper.ReadingBlock.Response

/-! On a word split at low faces, every unmarked piece descends to a line. The successful branch only needs the remaining mixed case. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

theorem card_pos (h : rankOn (silentSpace H C.waiting) T = 3) : 0 < T.card := by
  have hh := (full_on_support (projected_support (silentSpace H C.waiting) T)).1
  change rankOn (silentSpace H C.waiting) T ≤ T.card at hh
  omega

theorem OnTrial.select {b' : ℕ}
    (ht : OnTrial P G C H T L M A s) (hs : Monotone s)
    (he : s 0 = A / b')
    (hg : cycleSpace G ≤ H) (hr : rankOn (silentSpace H C.waiting) T = 3)
    (test : VisitTest G C P μ) (hm : Monotone R)
    (small : SmallRequest P G C H T L μ R p q e)
    (plain : ∀ i j y (ds : List (Visit d P)), Visits G C i j ds →
      Y0 (silentSpace H C.waiting) T L M A (A/b') y ds → Ledger.Paid T y (moves ds) →
      NoFace (silentSpace H C.waiting) T (A/b') y ds → Ask G C T y i j ds μ R p q e)
    (solve : ∀ j, p ≤ j → j ≤ q → OnUnplaced P G C H T L M A (A/b') μ R p j e)
    (hv : Visits G C a b cs) (hy : Y0 (silentSpace H C.waiting) T L M A (A/b') x cs)
    (hpool : PoolsAt G C cs) (hp : Ledger.Paid T x (moves cs)) :
    Ask G C T x a b cs μ R p q (readingCount d P (T.card-1) e) := by
  have hn := card_pos hr
  rw [← he] at solve hy plain
  let Y := fun y (ws : List (Visit d P)) =>
    Y0 (silentSpace H C.waiting) T L M A (s 0) y ws ∧ PoolsAt G C ws
  have rules : ReadingRules G C (silentSpace H C.waiting) T (s 0) s Y μ R p q (T.card-1) e := by
    refine ⟨?_,fun a b x cs hv h => plain a b x cs hv h.1,?_⟩
    · intro y u v h
      obtain ⟨hu,hv⟩ := Y0.split h.1
      exact ⟨⟨hu,h.2.divide.1⟩,hv,h.2.divide.2⟩
    intro i hi hi' l r y S cs V ds es vs u hv' hy' hp' ha hw
    rw [Nat.sub_add_cancel hn] at hw
    exact ht.respond hg hr hn hs test hm small hi hi' (solve i hi hi') hv' hy'.1 hy'.2 hp' ha hw
  exact reading_request G C _ T (s 0) s Y μ R p q (T.card-1) e test hm hs rules
    a b x cs hv ⟨hy,hpool⟩ hp

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
