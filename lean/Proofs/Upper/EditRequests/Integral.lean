import Statements.EditRequests
import Proofs.Upper.WeakBlocks.Split
import Proofs.Upper.ConePrices.Natural
import Proofs.Upper.RealDual.Theorem

/-! Integral requests for arbitrary alphabets of bounded columns.
A nonzero real solution yields a nonempty list. Partitioning the list
into sign-compatible blocks removes any dependence on the alphabet. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U V : Type} {i : I} {j : J} {u : U} {h t r n L M : ℕ}
    {T : ℕ → Finset I} {s : Finset ℕ} {w : List U} {f : U → Move I J}

namespace System

variable {A : J → U → ℤ} {g : V → U}

theorem finite_columns [Fintype J] (ha : ∀ j u, (A j u).natAbs ≤ M) :
    ∃ (V : Type) (_ : Fintype V) (g : V → U), ∀ u, ∃ i, ∀ j, A j (g i) = A j u := by
  let key := fun u j => (⟨(A j u + M).toNat,by have := ha j u; omega⟩ : Fin (2*M+1))
  choose g hg using (fun z : Set.range key => z.property)
  refine ⟨Set.range key,inferInstance,g,fun u => ⟨Set.rangeFactorization key u,fun j => ?_⟩⟩
  have h : key (g (Set.rangeFactorization key u)) j = key u j :=
    congrFun (hg (Set.rangeFactorization key u)) j
  have e := congrArg Fin.val h
  change (A j (g (Set.rangeFactorization key u)) + M).toNat = (A j u + M).toNat at e
  have := ha j (g (Set.rangeFactorization key u))
  have := ha j u
  omega

variable [Fintype V]

noncomputable def repeatList (g : V → U) (w : V → ℕ) :=
  (univ.toList.map fun i => List.replicate (w i) (g i)).flatten

theorem list_read (g : V → U) (w : V → ℕ) (f : U → ℤ) :
    ((repeatList g w).map f).sum = read (fun i => f (g i)) w := by
  rw [repeatList,List.map_flatten,List.sum_flatten,List.map_map,List.map_map,
    ← List.sum_toFinset _ univ.nodup_toList,toList_toFinset]
  refine sum_congr rfl ?_
  intro i _
  simp [mul_comm]

theorem member (g : V → U) {x : V → ℕ} {i : V} (hi : 0 < x i) :
    g i ∈ repeatList g x :=
  List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨i,mem_toList.mpr (mem_univ _),rfl⟩,
    List.mem_replicate.mpr ⟨hi.ne',rfl⟩⟩

def Found [Fintype J] (M : ℕ) (A : J → U → ℤ) :=
  ∃ w : List U, w ≠ [] ∧ w.length ≤ chunkSize (Fintype.card J) (M+1) ∧
    ∀ j, 0 ≤ (w.map (A j)).sum

variable [Fintype J]

theorem extract (ha : ∀ j u, (A j u).natAbs ≤ M) (g : V → U) {x : V → ℕ}
    (hx : ∀ j, 0 ≤ read (fun i => A j (g i)) x) {i : V} (hi : 0 < x i) : Found M A := by
  obtain ⟨ps,hp,hb⟩ := positive_partition A (repeatList g x) M
    (fun a _ j => ha j a) (fun j => by rw [list_read]; exact hx j)
  obtain ⟨b,h,he⟩ := List.mem_flatten.mp (hp.subset (member g hi))
  exact ⟨b,List.ne_nil_of_mem he,hb b h⟩

theorem trivial_cone (hm : 1 ≤ M) (ha : ∀ j u, (A j u).natAbs ≤ M)
    (hn : ¬Found M A) (g : V → U) {x : V → ℝ} (hx : 0 ≤ x)
    (he : ∀ j, 0 ≤ evaluate (fun i => A j (g i)) x) : x = 0 := by
  have hc := natural_weak hm (A := fun j i => A j (g i)) (fun j i => ha j (g i)) hx he
  apply hc.induction (Q := fun v => v = 0) rfl
  rintro _ y r ⟨v,_,hv,rfl⟩ rfl _
  have hz : v = 0 := by
    ext i
    exact Nat.eq_zero_of_not_pos fun hi => hn (extract ha g hv hi)
  ext i
  simp [hz]

theorem alternative (hm : 1 ≤ M) (ha : ∀ j u, (A j u).natAbs ≤ M) :
    Found M A ∨ ∃ y : J → ℝ, 0 ≤ y ∧ ∀ u, (∑ j, y j * A j u) ≤ -(M:ℝ) := by
  by_cases h : Found M A
  · exact Or.inl h
  right
  obtain ⟨E,_,g,hg⟩ := finite_columns ha
  let B : Matrix J E ℝ := Matrix.of fun j i => (A j (g i) : ℝ)
  have hx : Program.Feasible B 0 0 := ⟨le_rfl,by simp⟩
  let c : E → ℝ := fun _ => -(M:ℝ)
  have hl : ∀ x, Program.Feasible B 0 x → 0 ≤ c ⬝ᵥ x := by
    intro x hx
    have e : x = 0 := trivial_cone hm ha h g hx.1 (fun j => hx.2 j)
    simp [e]
  obtain ⟨y,hy,_⟩ := Program.prices hx hl
  refine ⟨y,hy.1,fun u => ?_⟩
  obtain ⟨i,hi⟩ := hg u
  simpa only [vecMul,dotProduct,B,of_apply,hi,c] using hy.2 i

end System

end VASS.Linear.Edit
