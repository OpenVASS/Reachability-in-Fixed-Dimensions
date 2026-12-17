import Statements.EditRequests

/-! Compress all prefix tests at a site according to the number of
permitted dates up through the test. An unused row is placed at the
horizon, where it repeats a final inequality. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U V : Type} {i : I} {j : J} {u : U} {h t r n L M : ℕ}
    {T : ℕ → Finset I} {s : Finset ℕ} {w : List U} {f : U → Move I J}

def dates (s : Finset ℕ) (t : ℕ) := s.filter fun r => r < t+1

theorem dates_mono (s : Finset ℕ) : Monotone (dates s) :=
  fun _ _ ht _ hr => mem_filter.mpr ⟨(mem_filter.mp hr).1,
    lt_of_lt_of_le (mem_filter.mp hr).2 (Nat.succ_le_succ ht)⟩

theorem dates_eq (e : (dates s t).card = (dates s r).card) : dates s t = dates s r := by
  rcases le_total t r with h|h
  · exact eq_of_subset_of_card_le (dates_mono s h) e.ge
  exact (eq_of_subset_of_card_le (dates_mono s h) e.le).symm

def represents (T : ℕ → Finset I) (s : Finset ℕ) (h : ℕ) (i : I) (k t : ℕ) :=
  t < h ∧ i ∉ T t ∧ (dates s t).card = k

noncomputable def position (T : ℕ → Finset I) (s : Finset ℕ) (h : ℕ) (i : I)
    (k : ℕ) : ℕ :=
  if he : ∃ t, represents T s h i k t then he.choose else h

theorem not_free {k : ℕ} (ht : t < h) (hi : i ∈ T t) : t ≠ position T s h i k := by
  unfold position
  split
  · next he =>
    intro e
    exact he.choose_spec.2.1 (e ▸ hi)
  exact ht.ne

theorem pick (hs : s.card ≤ n) (ht : t < h) (hi : i ∉ T t) :
    ∃ k : Fin (n+1), ∀ a ∈ s, a < position T s h i k + 1 ↔ a < t + 1 := by
  have hk : (dates s t).card ≤ n := (card_le_card (filter_subset ..)).trans hs
  let k : Fin (n+1) := ⟨(dates s t).card,Nat.lt_succ_of_le hk⟩
  have he : ∃ u, represents T s h i k u := ⟨t,ht,hi,rfl⟩
  have eq : dates s (position T s h i k) = dates s t := by
    rw [position,dif_pos he]
    exact dates_eq he.choose_spec.2.2
  refine ⟨k,fun a ha => ?_⟩
  have := Finset.ext_iff.mp eq a
  simpa [dates,ha] using this

end VASS.Linear.Edit
