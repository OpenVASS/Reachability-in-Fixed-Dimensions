import Statements.PathRank
import Proofs.Upper.PriceReduction.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}

variable [Fintype I] [Fintype O]

namespace Admissible

theorem zero (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) :
    Admissible X G s U 0 := ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ => evaluate_zero _⟩

theorem add (hz : Admissible X G s U z) (hq : Admissible X G s U q) :
    Admissible X G s U (z+q) := by
  constructor
  · intro i hi t ht he
    simp only [Pi.add_apply,hz.1 i hi t ht he,hq.1 i hi t ht he]
  intro t ht a j
  rw [Pi.add_apply,evaluate_add,hz.2 t ht a j,hq.2 t ht a j,zero_add]

theorem smul (hz : Admissible X G s U z) (c : ℝ) : Admissible X G s U (c • z) := by
  constructor
  · intro i hi t ht he
    simp only [Pi.smul_apply,hz.1 i hi t ht he]
  intro t ht a j
  rw [Pi.smul_apply,evaluate_smul,hz.2 t ht a j,mul_zero]

theorem neg (hz : Admissible X G s U z) : Admissible X G s U (-z) := by
  simpa using hz.smul (-1)

theorem sub (hz : Admissible X G s U z) (hr : r.inside s) :
    Admissible X G r U z := ⟨hz.1.sub hr Subset.rfl,fun _ ht => hz.2 _ (hr.times ht)⟩

theorem refines (hz : Admissible X G s U z) (he : H.Refines G s U) :
    Admissible X H s U z :=
  ⟨fun i hi t ht hc => hz.1 i hi t ht (fun h => hc (he i hi t ht h)),hz.2⟩

theorem refine (hz : Admissible X G s U z) (hx : Runs X G s U A b)
    (hs : ∀ t ∈ s.times, ∀ a, (F t a).smaller ((X t).frame a)) :
    Admissible (X.refine F) G s U z := by
  refine ⟨hz.1,?_⟩
  intro t ht a j
  have ha : ((X t).frame a).annihilates (pull ((X t).copy a) (z t)) := by
    intro k
    rw [pull_apply,hz.2 t ht a k]
  rw [← pull_apply]
  exact Frame.smaller.annihilates ((hx.valid t ht).spaces a) (hs t ht a) ha j

end Admissible

theorem mem_rows : y ∈ X.rows G s U P t ↔
    ∃ z, Admissible X G s U z ∧ ∀ i ∈ P, z t i = y i := by
  refine ⟨?_,fun h => Submodule.subset_span h⟩
  intro hy
  unfold Track.rows at hy
  induction hy using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨_,Admissible.zero X G s U,fun i _ => rfl⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨z,hz,he⟩ := ha
    obtain ⟨q,hq,hf⟩ := hb
    exact ⟨z+q,hz.add hq,fun i hi => by simp only [Pi.add_apply,he i hi,hf i hi]⟩
  | smul c _ _ h =>
    obtain ⟨z,hz,he⟩ := h
    exact ⟨c • z,hz.smul c,fun i hi => by simp only [Pi.smul_apply,he i hi]⟩

theorem Admissible.mem (hz : Admissible X G s U z) (P : Finset O) (t : ℕ) :
    z t ∈ X.rows G s U P t := mem_rows.mpr ⟨z,hz,fun _ _ => rfl⟩

end VASS.Ordinary.Travel.Pricing
