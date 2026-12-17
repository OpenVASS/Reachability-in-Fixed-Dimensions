import Proofs.Upper.EditSelection.Idles
import Proofs.Upper.EditGrid.Theorem

/-! If no short request is available, every small subset of positions
has the bounded ordered prices required for rounding. -/

namespace VASS.Linear.Edit

theorem Request.map {I J U V : Type} {T : ℕ → Finset I} {h : ℕ} {f : U → Move I J}
    {g : V → Move I J} {w : List U} (hw : Request h T f w) (e : U → V)
    (he : ∀ u, g (e u) = f u) : Request h T g (w.map e) := by
  refine ⟨by simpa using hw.positive,?_,?_,?_⟩
  · simpa only [List.map_map,Function.comp_def,he] using hw.final
  · simpa only [List.map_map,Function.comp_def,he] using hw.observed
  simpa only [debit,List.map_map,Function.comp_def,he] using hw.tested

end VASS.Linear.Edit

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Linear.Edit Finset Matrix Shorten
open scoped Classical

namespace Edits

variable {I J U : Type} {d k h t L M C R r E n : ℕ} {T : ℕ → Finset I}
    {A : Lot d I J} {G : U → Lot d I J} {p : ℕ → I → ℝ} {z : J → ℝ}
    {x : U → ℝ} {i : I} {j : J} {u : U} {c : ℝ}
    {B D : ℕ} {s : Finset ℕ} {P : Rates I J} {F : Flow I}

theorem lift_selected {V : Type} (e : V → U)
    (hs : Selected h T (G ∘ e) R B) : Selected h T G R B := by
  obtain ⟨w,hw,hg⟩ := hs
  let emb : Choice (G ∘ e) R → Choice G R := fun u => ⟨e u.1,u.2⟩
  exact ⟨w.map emb,by simpa using hw,hg.map emb (fun _ => rfl)⟩

theorem amount_le : power C M * M ≤ amount C L M :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos L)).trans (Nat.le_succ _)

theorem entries_le : power C M * M * L ≤ amount C L M :=
  (Nat.mul_le_mul_left _ (Nat.le_succ L)).trans (Nat.le_succ _)

variable [Fintype I] [Fintype J]

theorem alternatives (hg : ∀ u, (G u).Valid h k L M T)
    (hs : s ⊆ range h) (hn : s.card ≤ n) (ht : ∀ u, (G u).item.time ∈ s) :
    Selected h T G (power C M)
        (requestBound (Fintype.card I) (Fintype.card J) n (amount C L M)) ∨
      ∃ (p : ℕ → I → ℝ) (z : J → ℝ), Monotone p ∧
        (∀ t < h, ∀ i ∈ T t, p t i = p (t+1) i) ∧
        ∀ u, (G u).Resists (power C M) p z := by
  have he := edit_requests h n (amount C L M) T (move G (power C M)) s hs hn
    (fun b => ht b.1) (fun b i => (b.2.limited (hg b.1) (.inl i)).trans entries_le)
    (fun b j => (b.2.limited (hg b.1) (.inr j)).trans entries_le)
    (Nat.succ_pos _)
  rcases he with h | ⟨p,z,hp,ho,hr⟩
  · exact .inl h
  right
  refine ⟨p,z,hp,ho,fun u b => ?_⟩
  exact (hr ⟨u,b⟩).trans (neg_le_neg (Nat.cast_le.mpr ((b.size (hg u)).trans amount_le)))

variable [Fintype U]

theorem subset_test (hh : 0 < h)
    (hplan : PricePlan d k (Fintype.card I + Fintype.card J) 0 L C)
    (hg : ∀ u, (G u).Valid h k L M T)
    (hn : ¬Selected h T G (power C M) (count (Fintype.card I) (Fintype.card J) C L M D))
    (hs : s ⊆ range h) (hc : s.card ≤ tests (Fintype.card I) (Fintype.card J)
      (coeff (Fintype.card I) C) D) :
    ∃ P : Rates I J, P.Box T (coeff (Fintype.card I) C) ∧
      ∀ u, (G u).item.time ∈ s → (G u).item.length ≤ P.value (G u).item := by
  let V := {u // (G u).item.time ∈ s}
  let e : V → U := Subtype.val
  have hv : ∀ u, ((G ∘ e) u).Valid h k L M T := fun u => hg (e u)
  rcases alternatives (C := C) hv hs hc (fun u => u.property) with h | ⟨p,z,hp,ho,hr⟩
  · exact False.elim (hn (lift_selected e h))
  obtain ⟨P,hP,he⟩ := subset_rates hh hplan hv hp ho hr
  exact ⟨P,hP,fun u hu => he ⟨u,hu⟩⟩

theorem rounded (hh : 0 < h) (hd : 1 ≤ D)
    (hplan : PricePlan d k (Fintype.card I + Fintype.card J) 0 L C)
    (hg : ∀ u, (G u).Valid h k L M T) (hv : ∀ u, (G u).item.Limited D) (hx : 0 ≤ x)
    (hn : ¬Selected h T G (power C M) (count (Fintype.card I) (Fintype.card J) C L M D)) :
    ∃ P : Rates I J, P.Box T (coeff (Fintype.card I) C) ∧
      (∑ u, x u * (G u).item.length) ≤ 2 * ∑ u, x u * P.value (G u).item :=
  edit_grid h _ D T (items G) x hd (fun u => (hg u).time) hv hx
    (fun _ => subset_test hh hplan hg hn)

end Edits

end VASS.Ordinary.Travel.Pricing
