import Proofs.Upper.ReadingBlock.Location

/-! A settled suffix pays for a replacement prefix without any further height choice beyond planar selection. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

def SmallRequest (P : ℕ) (G : List (Arc d)) (C : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (L : ℕ) (μ R : ℕ → ℕ) (p q e : ℕ) :=
  ∀ i, p ≤ i → i ≤ q → ∀ S ⊆ T, rankOn (silentSpace H C.waiting) S ≤ 2 →
    ∀ a b x (cs : List (Visit d P)), Visits G C a b cs → cs.length ≤ 2*(L+1) →
    x ∈ silentSpace H C.waiting → Ledger.Paid S x (moves cs) →
    Ask G C S x a b cs μ R p i e

theorem small_request : ∃ c, ∀ {d P L K : ℕ} (G : List (Arc d)) (C : Chunk d)
    (H : Space d) (T : Finset (Fin d)) (μ R : ℕ → ℕ) (p q : ℕ),
    let n := 2*(L+1)
    let e := testCost d 0 (Fintype.card (Letter d P))
    cycleSpace G ≤ H → (∃ v ∈ silentSpace H C.waiting, Available T v) →
    1 ≤ K → (∀ D, PhysicalRetention G C P D K) → VisitTest G C P μ → Monotone R →
    (∀ v, G.length ≤ μ v) → (∀ v, BoundUpdates G (μ v)) →
    (∀ v, pieces d n K (ratio c d P n K) * (4*d+2) ≤ μ v) →
    SmallRequest P G C H T L μ R p q e := by
  obtain ⟨c,hc⟩ := planar_ask
  refine ⟨c,?_⟩
  intro d P L K G C H T μ R p q n e hg hv hk hret test hm hl hu hfee
    i _ _ S hS hs a b x cs hcs hn hx hp
  obtain ⟨v,hv,hv₁,hv₂⟩ := hv
  exact hc G C H S μ R p i hg hs ⟨v,hv,hv₁,fun j hj => hv₂ j (hS hj)⟩ hk
    (fun J _ => (hret J).forget) test hm hl hu hfee a b x cs hcs hn hx hp

theorem Trial.reserve {γ τ : ℝ}
    (ht : Trial G C H T S J a b W.first j k x cs (W::ds) es vs Ω β γ τ)
    (hb : PaidBlock G C T S J a W.first x cs (W::ds) es vs fs m t' g)
    (hr : rankOn (silentSpace H C.waiting) T = 3)
    (hy : Y0 (silentSpace H C.waiting) T L M A β x (cs++(W::ds)++es++vs))
    (hs : SettledBlock T x cs (W::ds) es vs fs)
    (test : VisitTest G C P μ) (hm : Monotone R)
    (hi : p ≤ i) (hi' : i ≤ q) (ha : AllRaised G C (R i) W.last)
    (small : SmallRequest P G C H T L μ R p q e) :
    Ask G C T x a b (cs++(W::ds)++es++vs) μ R p i e := by
  have h := settle_on_word hb hs
  have hv := (ht.supply.append ht.payment).append ht.last
  rw [List.cons_append,List.cons_append] at h hv
  rw [List.append_assoc cs,List.append_assoc cs,List.cons_append,List.cons_append]
  apply h.ask ht.before hv test hm ha
  intro ys hv' hl hp
  have hs' : rankOn (silentSpace H C.waiting) S ≤ 2 := by
    have := ht.left.rank
    omega
  have hn := hy.length
  simp only [List.length_append] at hn
  exact small i hi hi' S ht.left.subset hs' _ _ _ _ hv' (by omega) hy.start hp

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
