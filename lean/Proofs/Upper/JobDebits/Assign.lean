import Statements.JobDebits
import Proofs.Upper.BandJobs.Theorem

/-! The change of the global debit equals the actual erased update
at the position. Outside its free set this uses restoration on the
tested coordinates, not just the masked stock entry. -/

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

theorem actions_cons (z : Job d K I) (v : List (Job d K I)) (a : K) (t : ℕ) :
    actions (z :: v) a t = (z.atPlace a t).toList ++ actions v a t := by
  simp only [actions,List.filterMap_cons]
  cases z.atPlace a t <;> rfl

theorem debits_cons (D : K → Shorten.Slot d I) (Y : K → ℕ → Place d)
    (z : Job d K I) (v : List (Job d K I)) (a : K) (t : ℕ) (i : Fin d) :
    debits D Y (z :: v) a t i =
      (if (z.move D Y).time < t then (z.move D Y).stock (a,i) else 0) +
      debits D Y v a t i := by simp [debits,debit]

theorem Job.Valid.time (hz : Jb.Valid E h D Y b) (hh : 0 < h) :
    (Jb.move D Y).time < h := by
  cases Jb with
  | apply => exact hz.1
  | «omit» => exact hh

theorem Job.Valid.step (hz : Jb.Valid E h D Y b) (t : ℕ) (hi : i ∈ (D a).guard) :
    (if (Jb.move D Y).time < t+1 then (Jb.move D Y).stock (a,i) else 0) =
    (if (Jb.move D Y).time < t then (Jb.move D Y).stock (a,i) else 0) +
    effect ((Jb.atPlace a t).toList.flatMap Action.erased) i := by
  cases Jb with
  | «omit» => simp [Job.move,Job.atPlace]
  | apply a' s z =>
    by_cases he : a = a'
    · subst a'
      by_cases ht : t = s
      · subst s
        by_cases hu : i ∈ (Y a t).free
        · simp [Job.move,Job.atPlace,hu]
        have hg := hz.2.2.2.2.2.2.2 i (mem_sdiff.mpr ⟨hi,hu⟩)
        simp [Job.move,Job.atPlace,hu,hg]
      simp [Job.move,Job.atPlace,ht,show s < t+1 ↔ s < t by omega]
    simp [Job.move,Job.atPlace,he]

theorem debit_step (hv : ∀ z ∈ v, Job.Valid E h D Y b z)
    (t : ℕ) (hi : i ∈ (D a).guard) :
    debits D Y v a (t+1) i =
      debits D Y v a t i + effect ((actions v a t).flatMap Action.erased) i := by
  induction v with
  | nil => simp [debits,debit,actions]
  | cons z v ih =>
    rw [debits_cons,debits_cons,actions_cons,List.flatMap_append,effect_append,
      (hv z List.mem_cons_self).step t hi,ih (fun u hu => hv u (List.mem_cons_of_mem _ hu))]
    exact add_add_add_comm ..

theorem Jobs.allows [Fintype K] (hv : Jobs E h D Y b v) (a : K) (t : ℕ) :
    (Y a t).Allows E (D a).graph (D a).guard (actions v a t) := by
  refine ⟨(List.length_filterMap_le ..).trans hv.length,?_⟩
  intro z hz
  obtain ⟨u,hu,he⟩ := List.mem_filterMap.mp hz
  have h := hv.valid u hu
  cases u with
  | «omit» => contradiction
  | apply a' s z' =>
    rw [Job.atPlace] at he
    split at he
    · next he' =>
      obtain ⟨rfl,rfl⟩ := he'
      obtain rfl := Option.some.inj he
      exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
    contradiction

end VASS.Ordinary.Travel.Pricing.Tiles
