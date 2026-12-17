import Proofs.Upper.RootStock.Bands

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}
    {l u' : O → ℝ} {c : ℝ}
    {f : Layout.Key s O → ℝ}

open Track

variable [Fintype I] [Fintype O] [DecidableEq O]

omit [DecidableEq O] in
theorem Runs.agree_sites (hx : Runs X G s U A b) (ht : t ∈ s.times)
    (hz : (X t).permits y) (he : ∀ i ∈ U, w i = y i) : (X t).permits w := by
  intro a j
  rw [← hz a j]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · rw [he i hi]
  · simp [applyInt,dot,(hx.live t ht i hi).2.2]

theorem test_frame (X : Track d I J K O) (G : Layout O) (s : Span) (P : Finset O)
    (t : ℕ) (a : Slots s K × I) (f : Layout.Key s O → ℝ) :
    evaluate (X.tests G s P t (.inl a)) f =
      evaluate (applyInt ((X a.1.1.val).copy a.1.2)
        (((X a.1.1.val).frame a.1.2).gen a.2)) (G.unpack s f a.1.1.val) :=
  Layout.eval_put ..

theorem test_site (X : Track d I J K O) (G : Layout O) (s : Span) (P : Finset O)
    (t : ℕ) (i : ↥P) (f : Layout.Key s O → ℝ) :
    evaluate (X.tests G s P t (.inr i)) f = G.unpack s f t i.val := by
  simp [tests,evaluate,Layout.unpack]

theorem test_values :
    (∀ a, bandValue s K I P l a ≤ evaluate (X.tests G s P t a) f ∧
          evaluate (X.tests G s P t a) f ≤ bandValue s K I P u' a) ↔
      Admissible X G s U (G.unpack s f) ∧
      ∀ i ∈ P, l i ≤ G.unpack s f t i ∧ G.unpack s f t i ≤ u' i := by
  constructor
  · intro h
    refine ⟨⟨G.fixed_unpack s f U,?_⟩,?_⟩
    · intro a ha k j
      have he := h (.inl ((⟨a,ha⟩,k),j))
      rw [test_frame] at he
      exact le_antisymm he.2 he.1
    intro i hi
    have he := h (.inr ⟨i,hi⟩)
    rw [test_site] at he
    exact he
  · rintro ⟨hz,h⟩ (a|i)
    · rw [test_frame,hz.2 _ a.1.1.property a.1.2 a.2]
      exact ⟨le_rfl,le_rfl⟩
    rw [test_site]
    exact h _ i.property

theorem Runs.tests_fit (hx : Runs X G s U A b) (P : Finset O) (t : ℕ) :
    Fits (A.width * (1 * A.space) + 1) (X.tests G s P t) := by
  have hv (a : Slots s K) := Layout.put_supported
    (hx.supported a.1.property a.2) G s a.1.val
  have hf := generators_fit (U:=X.frames s) (hx.valid _ hx.good.lo_mem).terms hv
    (fun a => (hx.valid _ a.1.property).spaces a.2)
  rintro (a|i) j
  · exact (hf a j).trans (Nat.le_succ _)
  simp only [tests,Sum.elim_inr]
  split <;> simp

theorem Runs.tests_outside (hx : Runs X G s U A b) (hp : P ⊆ U) (t : ℕ) :
    ∀ a, ∀ i ∉ G.path s U (bandDate s K I P t a), X.tests G s P t a i = 0 := by
  have hv (a : Slots s K) := Layout.put_supported
    (hx.supported a.1.property a.2) G s a.1.val
  rintro (a|j) i hi
  · exact generators_outside hv (X.frames s) a i hi
  simp only [tests,Sum.elim_inr]
  apply if_neg
  rintro rfl
  exact hi (Layout.key_mem (hp j.property) G s t)

end VASS.Ordinary.Travel.Pricing
