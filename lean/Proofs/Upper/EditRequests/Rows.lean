import Proofs.Upper.EditRequests.Positions
import Proofs.Upper.EditRequests.Integral

/-! The request conditions as weak integer rows. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U V : Type} {i : I} {j : J} {u : U} {h t r n L M : ℕ}
    {T : ℕ → Finset I} {s : Finset ℕ} {w : List U} {f : U → Move I J}

namespace Test

abbrev Index (I J : Type) (n : ℕ) := (I ⊕ J) ⊕ (I ⊕ J) ⊕ (I × Fin (n+1))

theorem card (I J : Type) [Fintype I] [Fintype J] (n : ℕ) :
    Fintype.card (Index I J n) = rowCount (Fintype.card I) (Fintype.card J) n := by
  simp [Index,rowCount,Fintype.card_prod,Fintype.card_sum]

def full (f : U → Move I J) : I ⊕ J → U → ℤ
  | .inl i, u => (f u).stock i
  | .inr j, u => (f u).obs j

noncomputable def rows (f : U → Move I J) (T : ℕ → Finset I) (s : Finset ℕ) (h n : ℕ) :
    Index I J n → U → ℤ
  | .inl a, u => full f a u
  | .inr (.inl a), u => -full f a u
  | .inr (.inr (i,k)), u =>
    -(if (f u).time < position T s h i k + 1 then (f u).stock i else 0)

theorem bounded (hx : ∀ u i, ((f u).stock i).natAbs ≤ M)
    (hz : ∀ u j, ((f u).obs j).natAbs ≤ M) (a : Index I J n) (u : U) :
    (rows f T s h n a u).natAbs ≤ M := by
  have hh : ∀ j, (full f j u).natAbs ≤ M := by
    rintro (i|j)
    · exact hx _ _
    · exact hz _ _
  rcases a with a|(a|⟨i,k⟩)
  · exact hh a
  · rw [rows,Int.natAbs_neg]
    exact hh a
  rw [rows,Int.natAbs_neg]
  split
  · exact hx _ _
  simp

theorem negative (w : List U) (g : U → ℤ) :
    (w.map fun u => -g u).sum = -(w.map g).sum := by
  induction w with
  | nil => simp
  | cons u w ih => simp [ih,add_comm]

theorem request (hs : s.card ≤ n) (ht : ∀ u, (f u).time ∈ s)
    (hw : w ≠ []) (he : ∀ j, 0 ≤ (w.map (rows f T s h n j)).sum) : Request h T f w := by
  have eq : ∀ a, (w.map (full f a)).sum = 0 := by
    intro a
    have h₁ : 0 ≤ (w.map (full f a)).sum := he (.inl a)
    have h₂ : 0 ≤ (w.map fun u => -full f a u).sum := he (.inr (.inl a))
    rw [negative] at h₂
    omega
  refine ⟨hw,fun i => eq (.inl i),fun j => eq (.inr j),?_⟩
  intro t h₁ i hi
  obtain ⟨k,hk⟩ := pick hs h₁ hi
  have h₂ := he (.inr (.inr (i,k)))
  have h₃ : rows f T s h n (.inr (.inr (i,k))) =
      fun u => -(if (f u).time < t+1 then (f u).stock i else 0) := by
    ext u
    simp only [rows,hk _ (ht u)]
  rw [h₃,negative] at h₂
  exact neg_nonneg.mp h₂

theorem extract [Fintype I] [Fintype J] (hs : s.card ≤ n) (ht : ∀ u, (f u).time ∈ s)
    (he : System.Found M (rows f T s h n)) :
    ∃ w, w.length ≤ requestBound (Fintype.card I) (Fintype.card J) n M ∧ Request h T f w := by
  obtain ⟨w,hw,hc,hg⟩ := he
  rw [card] at hc
  exact ⟨w,hc,request hs ht hw hg⟩

end Test

end VASS.Linear.Edit
