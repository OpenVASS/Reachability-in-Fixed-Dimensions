import Proofs.Upper.EditGrid.Readings
import Proofs.Upper.OrderedRecords.Theorem

/-! Fix a single price grid point for the observations before deleting
records of small total weight. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}

theorem common {Z V : Type} [Fintype Z] (A : Z → Records V l)
    (ht : ∀ s ⊆ range h, s.card ≤ Fintype.card Z * n → ∃ z, (A z).Feasible s) :
    ∃ z, ∀ s ⊆ range h, s.card ≤ n → (A z).Feasible s := by
  by_contra! hn
  choose S hs hc he using hn
  have hl : (univ.biUnion S).card ≤ Fintype.card Z * n :=
    card_biUnion_le.trans ((sum_le_sum (fun z _ => hc z)).trans (by simp))
  obtain ⟨z,F,hF,hg⟩ := ht (univ.biUnion S)
    (biUnion_subset_iff_forall_subset.mpr fun z _ => hs z) hl
  exact he z ⟨F,hF,fun t h' => hg t (mem_biUnion.mpr ⟨z,mem_univ _,h'⟩)⟩

variable [Fintype I] [Fintype J]

theorem subset_grid (hd : 1 ≤ D) (hv : ∀ u, (v u).Limited D)
    (ht : ∀ s ⊆ range h, s.card ≤ tests (Fintype.card I) (Fintype.card J) K D →
      ∃ p : Rates I J, p.Box T K ∧ ∀ u, (v u).time ∈ s → (v u).length ≤ p.value (v u))
    (M : ℕ → ℝ) (hm : ∀ t, 0 ≤ M t) :
    ∃ p : Rates I J, p.Box T K ∧ ∃ g ⊆ range h,
      (∀ u, (v u).time ∈ g → 3*(v u).length/4 ≤ p.value (v u)) ∧
      8*(1+4*(K:ℝ)*D)*(∑ t ∈ range h \ g, M t) ≤ ∑ t ∈ range h, M t := by
  let w := 3*Fintype.card I
  let a := period (Fintype.card I) K D
  have ha : 0 < a := by unfold a period; positivity
  let N := Records.size (scale K D) a w
  have hs : ∀ s ⊆ range h, s.card ≤ Fintype.card (J → Grid K D) * N →
      ∃ Z : J → Grid K D, (records T v Z).Feasible s := by
    intro s hs hc
    rw [Fintype.card_fun,Fintype.card_fin] at hc
    obtain ⟨p,hp,hg⟩ := ht s hs hc
    exact ⟨code K D ∘ p.extra,fit_records hd hv hp hg⟩
  obtain ⟨Z,hZ⟩ := common (records T v) hs
  obtain ⟨g,hg,⟨F,hF,hg'⟩,he⟩ := Records.ordered_records (records T v Z) _ M ha
    (fun t _ => hm t) (fun t _ => active_width T t) hZ
  refine ⟨recover T Z F,recovered_box T Z hd hF,g,hg,fun _ => read_records hv hF hg',?_⟩
  have hm' := sum_nonneg (s := range h) (fun t _ => hm t)
  have hle : 0 < (w:ℝ)+1 := by positivity
  apply (mul_le_mul_iff_right₀ hle).mp
  rw [← mul_assoc,← mul_assoc]
  have eq : ((w:ℝ)+1)*8*(1+4*K*D) = a := by
    simp only [a,w,period,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [eq]
  exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm')

end VASS.Linear.Edit
