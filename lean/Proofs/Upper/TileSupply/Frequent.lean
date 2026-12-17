import Proofs.Upper.TileSupply.Count

/-! Retaining all copies of each sufficiently frequent key. This
applies also to the column types of the extra variables. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}
    {good ok : Row d → Prop} {X : Finset (Config d)}
    {P N D : ℕ}

section
variable {α β : Type} [DecidableEq α] {a' : α} {c u' : Multiset α}

def frequent (c : Multiset α) (N : ℕ) := c.filter fun a => N ≤ c.count a

def rare (c : Multiset α) (N : ℕ) := c.filter fun a => ¬ N ≤ c.count a

theorem frequent_le (c : Multiset α) (N : ℕ) : frequent c N ≤ c := Multiset.filter_le ..

theorem frequent_add (c : Multiset α) (N : ℕ) : frequent c N + rare c N = c :=
  Multiset.filter_add_not _ _

theorem frequent_count (h : a' ∈ frequent c N) : N ≤ (frequent c N).count a' := by
  have hn := (Multiset.mem_filter.mp h).2
  rw [frequent,Multiset.count_filter,if_pos hn]
  exact hn

theorem rare_bound (c : Multiset α) (N : ℕ) : (rare c N).card ≤ c.toFinset.card * N := by
  have he : ∀ a ∈ rare c N, a ∈ c.toFinset :=
    fun _ ha => Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp ha).1
  rw [← Multiset.sum_count_eq_card he]
  calc
    _ ≤ ∑ _a ∈ c.toFinset, N := by
      refine sum_le_sum fun a _ => ?_
      rw [rare,Multiset.count_filter]
      split <;> omega
    _ = _ := by simp

theorem enough (hc : ∀ a ∈ c, N ≤ c.count a) (hs : ∀ a ∈ u', a ∈ c)
    (hn : u'.card ≤ N) : u' ≤ c := by
  refine Multiset.le_iff_count.mpr fun a => ?_
  by_cases ha : a ∈ u'
  · exact (Multiset.count_le_card _ _).trans (hn.trans (hc _ (hs _ ha)))
  rw [Multiset.count_eq_zero_of_notMem ha]
  exact Nat.zero_le _

omit [DecidableEq α] in
theorem bind_card (c : Multiset α) (g : α → Multiset β) (hg : ∀ a ∈ c, (g a).card ≤ N) :
    (c.bind g).card ≤ c.card * N := by
  rw [Multiset.card_bind]
  refine (Multiset.sum_le_card_nsmul _ N ?_).trans ?_
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
    exact hg _ ha
  simp

end

theorem rare_loss (hs : ∀ e ∈ s, e.Valid G S m b) (N : ℕ) :
    covered s ≤ covered (frequent s N) + s.toFinset.card * N * b := by
  have he : covered (rare s N) ≤ (rare s N).card * b :=
    bind_card _ _ fun e he => (hs e (Multiset.mem_filter.mp he).1).2.1
  have h := covered_add (frequent s N) (rare s N)
  rw [frequent_add] at h
  rw [h]
  exact Nat.add_le_add_left (he.trans (Nat.mul_le_mul_right _ (rare_bound s N))) _

end VASS.Ordinary.Travel.Pricing.Tiles
