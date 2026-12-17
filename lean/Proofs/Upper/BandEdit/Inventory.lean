import Proofs.Upper.BandEdit.Collect

/-! The extra-column count, total removed size and joint observation
identity used to assemble the original inventory difference. -/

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

theorem job_columns (hv : ∀ z ∈ v, Job.Valid E h D Y b z) :
    (v.flatMap Job.columns).length ≤ v.length * E.copies ∧ v.flatMap Job.columns ⊆ b := by
  induction v with
  | nil => simp
  | cons z v ih =>
    obtain ⟨hn,hs⟩ := ih fun u hu => hv u (List.mem_cons_of_mem _ hu)
    have hz := hv z List.mem_cons_self
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm _ E.copies,List.append_subset]
    cases z with
    | apply => exact ⟨Nat.add_le_add (Nat.zero_le _) hn,List.nil_subset _,hs⟩
    | «omit» c r =>
      rw [Job.columns,List.length_replicate]
      refine ⟨Nat.add_le_add hz.2.2 hn,?_,hs⟩
      intro e he
      rw [(List.mem_replicate.mp he).2]
      exact hz.1

def Job.units (z : Job d K I) := z.value (fun _ => List.length) List.length

theorem job_units (hv : ∀ z ∈ v, Job.Valid E h D Y b z) (hb : 1 ≤ E.block) :
    v.length ≤ (v.map Job.units).sum ∧
      (v.map Job.units).sum ≤ v.length * (E.copies * E.block) := by
  induction v with
  | nil => simp
  | cons z v ih =>
    obtain ⟨hl,hr⟩ := ih fun u hu => hv u (List.mem_cons_of_mem _ hu)
    have hz := hv z List.mem_cons_self
    have ha : 1 ≤ z.units ∧ z.units ≤ E.copies * E.block := by
      cases z with
      | apply => exact ⟨hz.2.2.2.2.1,hz.2.2.2.2.2.1⟩
      | «omit» =>
        rw [Job.units,Job.value,List.length_replicate]
        exact ⟨hz.2.1,hz.2.2.trans (Nat.le_mul_of_pos_right _ hb)⟩
    rw [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    omega

theorem row_value (D : K → Shorten.Slot d I) (Y : K → ℕ → Place d) (j : I)
    (z : Job d K I) :
    z.value (fun a => reading ((D a).row j)) (fun l => total l j) =
      (z.move D Y).obs j := by
  cases z with
  | apply => rfl
  | «omit» => simp [Job.value,Job.move,total]

variable [Fintype K]

theorem Jobs.amount (hv : Jobs E h D Y b v) (he : E.Sized d) :
    let n := (∑ a, (removals (actions v a) h).length) + (v.flatMap Job.columns).length
    1 ≤ n ∧ n ≤ E.length := by
  have heq := collect (g := fun _ => List.length) (f := List.length) hv.valid
    (fun _ => rfl) (fun _ _ _ => List.length_append) rfl (fun _ _ => List.length_append)
  dsimp only
  rw [heq]
  obtain ⟨hl,hr⟩ := job_units hv.valid he.block
  refine ⟨(Nat.succ_le_of_lt (List.length_pos_of_ne_nil hv.request.positive)).trans hl,hr.trans ?_⟩
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv.length)).trans he.fits

theorem Jobs.observed (hv : Jobs E h D Y b v) (j : I) :
    (∑ a, reading ((D a).row j) (removals (actions v a) h)) +
      total (v.flatMap Job.columns) j = 0 := by
  have heq := collect (g := fun a => reading ((D a).row j)) (f := fun l => total l j)
    hv.valid (fun _ => rfl) (fun _ => reading_append _) rfl (by simp [total])
  rw [heq]
  exact (congrArg List.sum (List.map_inj_left.mpr fun z _ => row_value D Y j z)).trans
    (hv.request.observed j)

end VASS.Ordinary.Travel.Pricing.Tiles
