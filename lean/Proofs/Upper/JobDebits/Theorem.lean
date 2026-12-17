import Proofs.Upper.JobDebits.Assign

/-! The global length allowance controls the magnitude of every
prefix debit. Nonfree tests use the sign condition just before each
position, and the zero final sum gives the original base. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}
    {Z : Action d} {Jb : Job d K I} {v : List (Job d K I)} {u : Index h Y b}
    {s : ℕ} {xs : List (Job d K I)}

theorem Job.no_stock [Fintype K] (D : K → Shorten.Slot d I) (Y : K → ℕ → Place d)
    (u : Job d K I) (ai : K × Fin d) (hs : ai ∉ sites Y (u.move D Y).time) :
    (u.move D Y).stock ai = 0 := by
  obtain ⟨a,i⟩ := ai
  rw [mem_sites] at hs
  cases u with
  | «omit» => rfl
  | apply a' s z =>
    change i ∉ (Y a s).free at hs
    simp only [move]
    refine if_neg ?_
    rintro ⟨rfl,hi⟩
    exact hs hi

theorem Job.Valid.bound (hz : Jb.Valid E h D Y b)
    (hv : ∀ a, BoundUpdates (D a).graph E.edge) (a : K) (i : Fin d) :
    ((Jb.move D Y).stock (a,i)).natAbs ≤ E.copies * E.block * E.edge := by
  cases Jb with
  | «omit» => simp [move]
  | apply a' t z =>
    simp only [move]
    split
    · exact (effect_bound hz.2.2.2.2.2.2.1 i E.edge (fun e he => hv a' e he i)).trans
        (Nat.mul_le_mul_right _ hz.2.2.2.2.2.1)
    simp

theorem prefix_debit (hw : ∀ z ∈ v, Job.Valid E h D Y b z)
    (hv : ∀ a, BoundUpdates (D a).graph E.edge) (a : K) (t : ℕ) (i : Fin d) :
    (debits D Y v a t i).natAbs ≤ v.length * (E.copies * E.block * E.edge) := by
  induction v with
  | nil => simp [debits,debit]
  | cons z v ih =>
    rw [debits_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine (Int.natAbs_add_le ..).trans
      (Nat.add_le_add ?_ (ih fun u hu => hw u (List.mem_cons_of_mem _ hu)))
    split
    · exact (hw z List.mem_cons_self).bound hv a i
    simp

variable [Fintype K] [Fintype I]

theorem Table.certified (hc : Table E k h D A W V Y b) (hv : Jobs E h D Y b v) (a : K) :
    Certified E (D a) h (Y a) (actions v a) (debits D Y v a) := by
  refine ⟨fun t _ => hv.allows a t,?_,?_,?_,fun t _ i hi => debit_step hv.valid t hi⟩
  · intro t ht
    constructor
    · intro i _
      refine (prefix_debit hv.valid (fun a => (hc.chains a).graph.updates) a t i).trans ?_
      rw [← Nat.mul_assoc,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ hv.length)).trans hc.sized.fits)
    intro i hi
    exact hv.request.before (Job.no_stock D Y) ht (fun h => (mem_sdiff.mp hi).2
      (mem_sites.mp h))
  · intro i _
    simp [debits,debit]
  intro i _
  have he : (v.map fun z => if (Job.move D Y z).time < h then
      (Job.move D Y z).stock (a,i) else 0) =
      v.map fun z => (Job.move D Y z).stock (a,i) :=
    List.map_inj_left.mpr fun z hz => if_pos ((hv.valid z hz).time hc.horizon)
  rw [debits,debit,he]
  exact hv.request.final _

theorem job_debits : JobDebits := by
  intro d I K U _ _ E k h D A W V Y b v hc hv a
  have h := hc.certified hv a
  exact ⟨h,(hc.chains a).execute (hc.ends a).le h⟩

end VASS.Ordinary.Travel.Pricing.Tiles
