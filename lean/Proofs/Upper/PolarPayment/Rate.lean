import Proofs.Upper.PolarPayment.Cost
import Statements.PolarPayment
import Proofs.Upper.QuietPayment.Visits

/-! All tests use the old alphabet. Lengths, local variation and scale denominators only enlarge the site price. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

open Budget Bounds

theorem section_rate (a z c l u v w : ℕ) : ∃ t, a ≤ t ∧ ∀ d P L K,
    let M := selectionCost a 3 1 L
    let D := sectionWidth d P L M K z c l
    let n := 2*(L+1)
    d ≤ L → P ≤ L → K ≤ M →
    D + plainCost u v d L M D + pieces d n K (ratio w d P n K)*(4*d+2) ≤
      selectionCost t 3 1 L := by
  obtain ⟨f,hf⟩ := section_cost z c l u v w
  refine ⟨a+5+1+f+2,by omega,?_⟩
  intro d P L K M D n hd hp hk
  have hr : 2 ≤ 3 := by decide
  have hh : L+a ≤ M := selectionCost.ge ..
  have h : d+P+L+M+K ≤ 5*M := by omega
  have h' : d+P+L+M+K ≤ selectionCost (a+5+1) 3 1 L :=
    h.trans ((Nat.mul_le_mul_left 5 (selectionCost.mono (Nat.le_add_right a 5)
      le_rfl le_rfl le_rfl)).trans (selectionCost.product hr (by omega)))
  exact (hf d P L M K).trans ((elementary_mono f h').trans
    (selectionCost.compose hr le_rfl le_rfl))

theorem reading_rate (g : ℕ) : ∃ u t, ∀ d P n k, d ≤ n → P ≤ n → k ≤ d →
    let e := elementary u n + 1
    let e' := elementary t n + 1
    elementary g n+1 ≤ e ∧ testCost d 0 (Fintype.card (Letter d P)) ≤ e ∧ e ≤ e' ∧
      readingCount d P k e ≤ e' := by
  obtain ⟨u,hu⟩ := alphabet_budget g
  obtain ⟨c,hc⟩ := reading_bound
  have h := elementary_start (id : ℕ → ℕ)
  have he := (h.elementary u).add (.const 1)
  obtain ⟨t,ht⟩ := he.add ((((h.add h).add h).add he).elementary c)
  refine ⟨u,t,?_⟩
  intro d P n k hd hp hk e e'
  obtain ⟨hu',ha⟩ := hu d n P hd hp
  refine ⟨hu',le_trans ?_ ha,?_⟩
  · unfold testCost testBase
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
  have hs : e + elementary c (n+n+n+e) ≤ elementary t n := ht n
  have hr := (hc d P k e).trans (elementary_mono c (show d+P+k+e ≤ n+n+n+e by omega))
  unfold e'
  omega

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
