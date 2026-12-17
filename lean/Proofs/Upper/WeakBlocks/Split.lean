import Statements.WeakBlocks
import Proofs.Upper.ReturnPrices.Reading
import Proofs.Upper.Aligned.Partition
import Proofs.Upper.Blocks.Cover

namespace VASS.Linear

theorem positive_partition {α J : Type} [Fintype J] (f : J → α → ℤ) (w : List α)
    (M : ℕ) (hb : ∀ a ∈ w, ∀ j, (f j a).natAbs ≤ M)
    (hp : ∀ j, 0 ≤ (w.map (f j)).sum) :
    ∃ ps : List (List α), w.Perm ps.flatten ∧
      ∀ b ∈ ps, b.length ≤ chunkSize (Fintype.card J) (M+1) ∧
        ∀ j, 0 ≤ (b.map (f j)).sum := by
  let e := Fintype.equivFin J
  obtain ⟨ps,he,hg⟩ := aligned_partition (fun a i => f (e.symm i) a) w M
    (fun a ha _ => hb a ha _)
  refine ⟨ps,he,fun b h => ⟨(hg _ h).1,fun j => ?_⟩⟩
  have hu := ((hg _ h).2 (e j)).1 (hp _)
  simpa [sumRows] using hu

end VASS.Linear

namespace VASS.Ordinary.Travel.Pricing

open Linear.Timeline Matrix

variable {d L M H R C E k r h : ℕ} {I J K : Type}
  {Q : Query d J} {A : I → Arc d → ℤ} {F : Account I}
  {x : K → ℝ} {date : K → ℕ} {u v w z : List (Arc d)} {a : Arc d}

variable {G : List (Arc d)} {S : Finset (Fin d)} {bs : List (List (Arc d))} {B : ℕ}

theorem reading_bound (hw : w ⊆ G) (h : Limited G A M) (i : I) :
    (reading (A i) w).natAbs ≤ w.length * M := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.cons_subset.mp hw
    rw [reading_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ M]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h i a ha) (ih hw))

theorem reading_flatten (f : Arc d → ℤ) (bs : List (List (Arc d))) :
    reading f bs.flatten = (bs.map (reading f)).sum := by
  induction bs <;> simp [*]

theorem block_flatten (h : ∀ b ∈ bs, Block G S B b) :
    Block G S (bs.length*B) bs.flatten := by
  induction bs with
  | nil => exact Block.empty ..
  | cons b bs ih =>
    rw [List.flatten_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (h b List.mem_cons_self).append (ih fun _ e => h _ (List.mem_cons_of_mem _ e))

theorem drop_empty {α : Type} (bs : List (List α)) :
    (bs.filter fun b => !b.isEmpty).flatten = bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ih]

end VASS.Ordinary.Travel.Pricing
