import Statements.BandJobs
import Proofs.Upper.BandRequest.Theorem

/-! Decode a choice on a retained pattern. The substitute returns
to the same projected base, so the erased inventory restores every
tested site even though its order need not give an executable word. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}
    {Z : Action d} {Jb : Job d K I} {v : List (Job d K I)} {u : Index h Y b}

theorem multiset_copies (w : List (Arc d)) (r : ℕ) :
    (copies w r : Multiset (Arc d)) = r • (w : Multiset (Arc d)) := by
  induction r with
  | zero => simp [copies]
  | succ r ih => rw [copies_succ,← Multiset.coe_add,ih,succ_nsmul,add_comm]

theorem erased_zero (hp : (y ++ z).Perm (copies w r)) (hy : Restores S y)
    (hw : Restores S w) : Restores S z := by
  intro i hi
  have h := ((hw.copies r).perm hp.symm) i hi
  rwa [effect_append,hy i hi,zero_add] at h

theorem Table.substitution [Fintype I] (hc : Table E k h D A W V Y b) (ht : t < h)
    (he : e ∈ (Y a t).pool) (f : (Tiles.native (D a) (Y a t) a t e).Removal E.copies) :
    ∃ z, Job.Valid E h D Y b z ∧ Job.move D Y z = f.move := by
  have hv := ((hc.chains a).supply t).valid e he
  have hw := hv.word
  let S := (D a).guard \ (Y a t).free
  let z : Action d := ⟨e,f.copiesUsed,f.replacement,f.erased⟩
  have hp : (f.replacement ++ f.erased).Perm (copies (e.word (D a).graph S) f.copiesUsed) :=
    f.perm
  have ha : z.Valid (D a).graph S := by
    refine ⟨f.low,f.valid.1,?_⟩
    exact (Multiset.coe_eq_coe.mpr hp).trans
      ((multiset_copies ..).trans (congrArg (f.copiesUsed • ·) hw.2.1))
  have hn : f.erased.length ≤ E.copies * E.block :=
    f.length.trans (Nat.mul_le_mul f.high (hv.length.le.trans hv.2.1))
  have hu := hp.subset.trans (copies_subset hw.2.2.trace.subset _)
  refine ⟨.apply a t z,⟨ht,ha,he,f.high,List.length_pos_of_ne_nil f.positive,hn,
    (List.append_subset.mp hu).2,erased_zero hp f.valid.1.zero hw.2.2.zero⟩,?_⟩
  have hs : (Job.move D Y (.apply a t z)).stock = f.move.stock := by
    funext ai
    rcases ai with ⟨a',i⟩
    simp only [Job.move,Lot.Removal.move,Tiles.native,makeLot,nativeMap,z]
    split <;> simp
  exact congrArg (fun s => Move.mk t s f.move.obs) hs

end VASS.Ordinary.Travel.Pricing.Tiles
