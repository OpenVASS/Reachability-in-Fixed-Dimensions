import Proofs.Upper.CommonMixture.Average

/-! Bound the outside return and the change in variation on
every interval by the weight spent on other plans times the
original total variation. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}
variable {u v : ℕ → ℝ} {E₀ : Finset ℕ} {s : ℝ} {f : ℕ → ℕ}
    {good bad : Finset (Window d)} {w : Window d}

theorem segment_travel (p : List (Stock d)) (i j : ℕ) (T : Finset (Fin d)) :
    travel T (segment p i j) ≤ travel T p := by
  have h := le_add_of_nonneg_left (a := travel T (p.drop i)) (travel_nonneg T (p.take i))
  rw [← travel_append,List.take_append_drop] at h
  exact (prefix_travel _ (List.take_prefix ..)).trans h

theorem joint_drop (h : Together p q m) (k : ℕ) :
    Together (p.drop k) (q.drop k) (m.drop k) := by
  induction h generalizing k with
  | nil => simp; exact .nil
  | cons h ih =>
    cases k with
    | zero => exact .cons h
    | succ k => exact ih k

theorem joint_segment (h : Together (scaled α p) (scaled β q) m) (i j : ℕ) :
    Together (scaled α (segment p i j)) (scaled β (segment q i j)) (segment m i j) := by
  simpa only [segment,scaled,List.map_take,List.map_drop] using (joint_drop h i).take (j-i)

theorem convex_travel (h : Together (scaled α p) (scaled β q) m)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (T : Finset (Fin d)) :
    travel T m ≤ α*travel T p + β*travel T q := by
  have hl : travel T m ≤ travel T (scaled α p ++ scaled β q) :=
    mass_le (fun i _ => h.preserves.2 i)
  rwa [travel_append,weighted_travel ha,weighted_travel hb] at hl

theorem budget_return (h : Budget I p q) (T : Finset (Fin d)) :
    travel T [p.sum-q.sum] ≤ travel T p := by
  have hl : travel T (q++[p.sum-q.sum]) ≤ travel T p := mass_le (fun i _ => h.2.2 i)
  rw [travel_append] at hl
  exact (le_add_of_nonneg_left (travel_nonneg ..)).trans hl

theorem mixture_cost (h : Together (scaled α p) (scaled β q) m)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (he : α+β = 1)
    (hg : Budget I p q) (ht : β*travel T p ≤ s) :
    travel T [p.sum-m.sum] ≤ s ∧
      ∀ i j, travel T (segment m i j) ≤ travel T (segment p i j) + s := by
  constructor
  · have hx : p.sum-m.sum = β • (p.sum-q.sum) := by
      rw [convex_total h,smul_sub,← sub_sub]
      have he' : α • p.sum + β • p.sum = p.sum := by rw [← add_smul,he,one_smul]
      rw [sub_eq_iff_eq_add.mpr (he'.symm.trans (add_comm ..))]
    have hl := (mul_le_mul_of_nonneg_left (budget_return hg T) hb).trans ht
    rw [← weighted_travel hb] at hl
    rw [hx]
    exact hl
  intro i j
  apply (convex_travel (joint_segment h i j) ha hb T).trans
  apply add_le_add (mul_le_of_le_one_left (travel_nonneg ..) (by linarith only [hb,he]))
  exact (mul_le_mul_of_nonneg_left ((segment_travel ..).trans (budget_travel hg T)) hb).trans ht

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
