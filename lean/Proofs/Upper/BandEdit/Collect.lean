import Statements.BandEdit
import Proofs.Upper.JobDebits.Theorem

/-! Sum any additive measurement of the erased inventories. Each
native job occurs in precisely one position and each extra job
occurs only in the column list. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Shorten Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}
    {Z : Action d} {Jb : Job d K I} {v : List (Job d K I)} {u : Index h Y b}
    {s : ℕ} {xs : List (Job d K I)}
    {Z' : Type} {g : K → List (Arc d) → Z'} {f : List (I → ℤ) → Z'}

def Job.columns : Job d K I → List (I → ℤ)
  | .apply _ _ _ => []
  | .omit c n => List.replicate n c

def Job.value (g : K → List (Arc d) → Z') (f : List (I → ℤ) → Z') : Job d K I → Z'
  | .apply a _ z => g a z.erased
  | .omit c n => f (List.replicate n c)

variable [AddCommMonoid Z']

theorem removal_sum (g : List (Arc d) → Z') (hg : g [] = 0)
    (ha : ∀ u v, g (u ++ v) = g u + g v) (l : ℕ → List (Action d)) (h : ℕ) :
    g (removals l h) = ∑ t ∈ range h, g ((l t).flatMap Action.erased) := by
  induction h with
  | zero => simp [removals,hg]
  | succ h ih => rw [removals_next,ha,ih,sum_range_succ]

variable [Fintype K]

theorem Job.Valid.once (hz : Jb.Valid E h D Y b) (hg : ∀ a, g a [] = 0) (hf : f [] = 0) :
    (∑ a, ∑ t ∈ range h, g a ((Jb.atPlace a t).toList.flatMap Action.erased)) +
      f Jb.columns = Jb.value g f := by
  cases Jb with
  | «omit» => simp [Job.atPlace,hg,Job.value,Job.columns]
  | apply a s z =>
    have hs : s ∈ range h := mem_range.mpr hz.1
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · rw [sum_eq_single_of_mem s hs]
      · simp [Job.atPlace,Job.columns,hf,Job.value]
      intro t _ ht
      simp [Job.atPlace,ht,hg]
    intro a' _ ha
    simp [Job.atPlace,ha,hg]

theorem collect (hv : ∀ z ∈ v, Job.Valid E h D Y b z)
    (hg : ∀ a, g a [] = 0) (hg' : ∀ a u w, g a (u ++ w) = g a u + g a w)
    (hf : f [] = 0) (hf' : ∀ u w, f (u ++ w) = f u + f w) :
    (∑ a, g a (removals (actions v a) h)) + f (v.flatMap Job.columns) =
      (v.map (Job.value g f)).sum := by
  simp only [fun a => removal_sum (g a) (hg a) (hg' a)]
  induction v with
  | nil => simp [actions,hg,hf]
  | cons z v ih =>
    simp only [actions_cons,List.flatMap_append,List.flatMap_cons,hg',hf',
      sum_add_distrib,List.map_cons,List.sum_cons]
    rw [add_add_add_comm,(hv z List.mem_cons_self).once hg hf,
      ih (fun u hu => hv u (List.mem_cons_of_mem _ hu))]

end VASS.Ordinary.Travel.Pricing.Tiles
