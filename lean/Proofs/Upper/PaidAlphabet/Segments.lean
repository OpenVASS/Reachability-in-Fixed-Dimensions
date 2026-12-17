import Proofs.Upper.PaidAlphabet.Range
import Proofs.Upper.RangeStock.Theorem

/-! Use a common allowance for every interval and add one test at each separator. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {V : SelectionRule G A T} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)} {I : Entrances G A L}
    {Q : Stock d → List (Visit d L) → Prop}

def RangeRule {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L : ℕ) (T : Finset (Fin d))
    (n K : ℕ) (Q : Stock d → List (Visit d L) → Prop) (D : ℕ) :=
  ∀ a b (cs vs : List (Visit d L)) x, Visits G A a b (cs++vs) → (cs++vs).length ≤ n →
    Ledger.Paid T x (moves (cs++vs)) → Regular T K x (cs++vs) →
    Retain.Range T D x cs vs → Ready G A T Q a x cs vs

theorem segments (hc : SelectionTest V I μ) (hr : Monotone R)
    (he : ClassQuery V I Q n μ R p q e) (hΩ : Ω.Nonempty)
    (hs : Earlier V I n μ R p q k Ω) (rule : RangeRule G A L T n K Q D)
    (hd : Retain.Ranges T D x cs t) (hu : Uses Visit.letter Ω cs)
    (hv : Visits G A a b cs) (hn : cs.length ≤ n) (hx : I.allows x) (hp : Ledger.Paid T x (moves cs))
    (hg : Regular T K x cs) :
    Query V x a b cs μ R p q ((t+1)*blockCost d k e) := by
  induction hd generalizing a with
  | @last x cs hh =>
    have h₁ : Ready G A T Q a x cs [] :=
      rule a b cs [] x (by simpa) (by simpa) (by simpa) (by simpa) hh
    have h₂ := one_range hc hr he hΩ hs (by simpa using hu : Uses Visit.letter Ω (cs++[]))
      hv (.nil _) hn hx hp h₁ (Query.nil (k:=0) (fun _ hi => hp.finish hi))
    rw [List.append_nil] at h₂
    exact h₂.raise (by simp [blockCost])
  | @cons x cs C ds t hh _ ih =>
    have h₁ := rule _ _ _ _ _ hv hn hp hg hh
    obtain ⟨c,hc',hd⟩ := hv.divide
    have hu' : Uses Visit.letter Ω ds := fun D h =>
      hu D (List.mem_append_right _ (List.mem_cons_of_mem C h))
    have hg' : Regular T K (x+(moves cs).sum+C.moves.sum) ds := by
      have h : Regular T K (x+(moves cs).sum) ([C]++ds) := hg.right
      simpa using h.right
    rw [moves_append,moves_cons] at hp
    rw [List.length_append,List.length_cons] at hn
    have hx' := I.step _ (Entrances.after hx hc') C hd.bounds.2.1
    have hl := ih hu' hd.bounds.2.2 (by omega) hx' hp.last.last hg'
    have ht := Query.ask_cons hc hr (Entrances.after hx hc') hd hp.last hl
    have h₀ := one_range hc hr he hΩ hs hu hc' hd (by omega) hx hp.first h₁ ht
    apply h₀.raise
    rw [Nat.succ_mul (t+1)]
    unfold blockCost
    omega

theorem regular_ask (hc : SelectionTest V I μ) (hr : Monotone R)
    (he : ClassQuery V I Q n μ R p q e) (hΩ : Ω.Nonempty)
    (hs : Earlier V I n μ R p q k Ω) (rule : RangeRule G A L T n K Q D) (hD : 1 ≤ D)
    (hu : Uses Visit.letter Ω cs) (hv : Visits G A a b cs)
    (hn : cs.length ≤ n) (hx : I.allows x) (hp : Ledger.Paid T x (moves cs)) (hg : Regular T K x cs) :
    Query V x a b cs μ R p q ((2*d+1)*blockCost d k e) := by
  obtain ⟨t,ht,hh⟩ := range_stock T D x cs hD hp
  have hT : T.card ≤ d := (Finset.card_le_univ T).trans (by simp)
  exact (segments hc hr he hΩ hs rule hh hu hv hn hx hp hg).raise
    (Nat.mul_le_mul_right _ (by omega))

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
