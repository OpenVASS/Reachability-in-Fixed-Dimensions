import Proofs.Upper.RankSelection.Choice

/-! Interpret answers to the alphabet induction as later plans.
The test allowance is additive in the number of old visits. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

open Alphabet

def held (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (c j : ℕ) :
    SelectionRule G A T where
  answer x a b n M h m := ∀ i l, i ≤ a → b ≤ l+1 → i ≤ l →
    Plan G A T x i l m c j (n*M) M h
  direct := by
    intro x a b n M h m hp i l hi hl hil
    apply Plan.fixed (hp i l hi hl hil)
    by_cases hm : M = 0
    · simp [hm]
    exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero hm) _)
  relax := by
    intro x a b n M h B t m hm ht hp i l hi hl hil
    exact (hp i l hi hl hil).relax le_rfl (Nat.mul_le_mul_left _ hm) hm ht
  append := by
    intro x a b c n k M h m t hab hbc h₁ h₂ i l hi hl hil
    let z := min b l
    have hu := h₁ i z hi (by unfold z;omega) (by unfold z;omega)
    have hv := h₂ z l (min_le_left ..) hl (min_le_right ..)
    rw [Nat.add_mul]
    exact hu.append hv le_rfl
  transfer := by
    intro x a b n M h m t he _ ht i l hi hl hil
    apply NestedWindows.map (ht i l hi hl hil)
    intro Y H _ _ hh
    obtain ⟨t,ha,hb,hp,hq⟩ := hh
    exact ⟨t,ha,hb,he.trans hp,hq⟩

theorem hold (hp : Plan G A T x a b m c j M M h) (hn : 1 ≤ n) :
    (held G A T c j).answer x a (b+1) n M h m := by
  intro i l hi hl _
  apply NestedWindows.map (hp.relax le_rfl (Nat.le_mul_of_pos_left _ hn) le_rfl le_rfl)
  exact fun _ _ _ _ hh => hh.mono hi (by omega)

theorem isolated {I : Entrances G A P} {V : SelectionRule G A T}
    (ht : SelectionTest V I μ) (hR : Monotone R) (hv : Visits G A a b cs)
    (hx : I.allows x) (hp : Ledger.Paid T x (moves cs)) :
    Query V x a b cs μ R p q cs.length := by
  induction hv generalizing x with
  | nil => exact Query.nil (fun _ hi => hp.start hi)
  | @cons F b cs hv hw ih =>
    have h := hp
    rw [moves_cons] at h
    simpa only [List.length_cons,Nat.add_comm 1] using
      Query.ask_cons ht hR hx (.cons hv hw) hp (ih (I.step _ hx F hv) h.last)

theorem from_query (hab : a ≤ b) (hn : cs.length ≤ n) (hm : ∀ v, μ v ≤ ν v)
    (hu : ∀ v, n*μ v ≤ ν v)
    (go : ∀ p q, Query (held G A T c j) x a (b+1) cs μ R p q k) :
    Choice G A T x a b (moves cs) c j ν R k 1 := by
  intro p q z hw
  obtain ⟨i,l,h₁,h₂⟩ := go p q p q z le_rfl le_rfl hw
  refine ⟨i,l,h₁,?_⟩
  rw [one_mul]
  exact (h₂ a b le_rfl le_rfl hab).relax le_rfl
    ((Nat.mul_le_mul_right _ hn).trans (hu _)) (hm _) le_rfl

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
