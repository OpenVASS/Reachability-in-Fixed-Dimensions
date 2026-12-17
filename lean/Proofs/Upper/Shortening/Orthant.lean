import Statements.Shortening
import Proofs.Upper.WeakBlocks.Split

namespace VASS.Ordinary.Travel.Pricing.Shorten

variable {d k l L M B H : ℕ} {I K U : Type} {A : I → U → ℤ}
  {n y f : Inventory d K U} {D : K → Slot d I} {s : Slot d I} {w : List (Arc d)}
  {u v : List U} {bs : List (List U)}

def total (A : I → U → ℤ) (u : List U) (i : I) := (u.map (A i)).sum

def agrees (x y : I → ℤ) :=
  ∀ i, (0 ≤ x i → 0 ≤ y i) ∧ (x i ≤ 0 → y i ≤ 0)

variable {x y z : I → ℤ}

theorem agrees.add (h : agrees x y) (g : agrees x z) : agrees x (y+z) :=
  fun i => ⟨fun a => add_nonneg ((h i).1 a) ((g i).1 a),
    fun a => add_nonpos ((h i).2 a) ((g i).2 a)⟩

theorem agrees.norm_add [Fintype I] (h : agrees x y) (g : agrees x z) :
    normI (y+z) = normI y + normI z := by
  rw [normI,normI,normI,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total 0 (x i) with he|he
  · exact Int.natAbs_add_of_nonneg ((h i).1 he) ((g i).1 he)
  · exact Int.natAbs_add_of_nonpos ((h i).2 he) ((g i).2 he)

theorem total_cons (A : I → U → ℤ) (u : List U) (bs : List (List U)) :
    total A (u::bs).flatten = total A u + total A bs.flatten := by
  funext i; simp [total]

variable [Fintype I]

theorem orthant_size (h : ∀ v ∈ bs, agrees x (total A v))
    (g : ∀ v ∈ bs, v.length ≤ B * normI (total A v)) :
    agrees x (total A bs.flatten) ∧ bs.flatten.length ≤ B * normI (total A bs.flatten) := by
  induction bs with
  | nil =>
    exact ⟨fun _ => ⟨fun _ => le_rfl,fun _ => le_rfl⟩,Nat.zero_le _⟩
  | cons u bs ih =>
    obtain ⟨a,b⟩ := ih (fun _ he => h _ (List.mem_cons_of_mem _ he))
      (fun _ he => g _ (List.mem_cons_of_mem _ he))
    have hu := h u List.mem_cons_self
    rw [total_cons,hu.norm_add a,Nat.mul_add,List.flatten_cons,List.length_append]
    exact ⟨hu.add a,Nat.add_le_add (g _ List.mem_cons_self) b⟩

theorem normI_eq_zero : normI x = 0 ↔ x = 0 := by
  simp [normI,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),funext_iff]

theorem same_sign_chunks (hl : Fintype.card I ≤ l)
    (hb : ∀ i a, a ∈ u → (A i a).natAbs ≤ L) :
    ∃ ps : List (List U), u.Perm ps.flatten ∧
      ∀ v ∈ ps, v.length ≤ baseSize l L ∧ agrees (total A u) (total A v) := by
  let e := Fintype.equivFin I
  obtain ⟨ps,hp,he⟩ := Linear.aligned_partition (fun a i => A (e.symm i) a) u L
    (fun a ha _ => hb _ a ha)
  refine ⟨ps,hp,fun v hv => ⟨(he v hv).1.trans ?_,fun i => ?_⟩⟩
  · exact Finset.single_le_sum (f := fun j => Linear.chunkSize j (L+1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  · simpa [Linear.sumRows,total] using (he v hv).2 (e i)

end VASS.Ordinary.Travel.Pricing.Shorten
