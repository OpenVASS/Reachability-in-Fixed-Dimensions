import Statements.OmitTests
import Proofs.Upper.StockLedger.Theorem

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {A B H : ℝ} {F : ℕ}

@[simp] theorem mass_zero (T : Finset (Fin d)) : mass T 0 = 0 := by simp [mass]

theorem mass_add (T : Finset (Fin d)) (x y : Stock d) :
    mass T (x+y) = mass T x + mass T y := by
  simp [mass,Finset.sum_add_distrib]

theorem mass_nonneg (h : ∀ i ∈ T, 0 ≤ x i) : 0 ≤ mass T x := Finset.sum_nonneg h

theorem mass_le (h : ∀ i ∈ T, x i ≤ y i) : mass T x ≤ mass T y :=
  Finset.sum_le_sum h

theorem mass_mono (h : T ⊆ R) (hx : ∀ i ∈ R, 0 ≤ x i) : mass T x ≤ mass R x :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i hi _ => hx i hi

theorem le_mass (hi : i ∈ T) (hx : ∀ j ∈ T, 0 ≤ x j) : x i ≤ mass T x :=
  Finset.single_le_sum hx hi

theorem mass_max (h : T.Nonempty) (x : Stock d) :
    ∃ i ∈ T, mass T x ≤ T.card * x i := by
  obtain ⟨i,hi,he⟩ := T.exists_max_image x h
  refine ⟨_,hi,?_⟩
  simpa [mass] using Finset.sum_le_sum he

@[simp] theorem travel_nil (T : Finset (Fin d)) : travel T [] = 0 := by simp [travel]

theorem travel_nonneg (T : Finset (Fin d)) (p : List (Stock d)) : 0 ≤ travel T p :=
  mass_nonneg fun i _ => expense_nonneg p i

theorem le_travel (hi : i ∈ T) (p : List (Stock d)) : expense p i ≤ travel T p :=
  le_mass hi fun _ _ => expense_nonneg _ _

theorem travel_append (T : Finset (Fin d)) (p q : List (Stock d)) :
    travel T (p++q) = travel T p + travel T q := by
  rw [travel,expense_append,mass_add]
  rfl

theorem travel_cons (T : Finset (Fin d)) (v : Stock d) (p : List (Stock d)) :
    travel T (v::p) = travel T [v] + travel T p :=
  travel_append T [v] p

theorem Floor.start (h : Floor T x p A) : A ≤ mass T x := by simpa using h _ List.nil_prefix

theorem Floor.last (h : Floor T x (p++q) A) : Floor T (x+p.sum) q A := by
  intro u hu
  have hg := h _ ((List.prefix_append_right_inj p).mpr hu)
  rwa [List.sum_append,← add_assoc] at hg

end VASS.Linear.Ledger
