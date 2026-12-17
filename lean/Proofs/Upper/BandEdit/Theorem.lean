import Proofs.Upper.BandEdit.Inventory

/-! Shortening on a specified sparse band. All quantified labels and
lists are the original inputs to (C.1). No request, rate, auxiliary
inventory or position data are hypotheses of the result. -/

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

variable [Fintype K]

theorem Edited.mono (he : Edited D A W V B) (hb : B ≤ N) : Edited D A W V N := by
  obtain ⟨y,f,hs,hl,hr,ho,hv⟩ := he
  exact ⟨y,f,hs,hl,hr.trans hb,ho,fun a => ⟨(hv a).1,(hv a).2.mono
    (Finset.Subset.refl _) (Nat.add_le_add_left hb _)⟩⟩

variable [Fintype I]

theorem Table.edit (hc : Table E k h D A W V Y b) (hv : Jobs E h D Y b v) :
    Edited D A W V (2 * E.budget) := by
  choose y hy using fun a => (job_debits E k h D A W V Y b v hc hv a).2
  obtain ⟨hn,hs⟩ := job_columns hv.valid
  obtain ⟨l,r,hp,hr,ho⟩ := hc.extra.use (v.flatMap Job.columns)
    (hn.trans (Nat.mul_le_mul_right _ hv.length)) hs
  let f : Inventory d K U := ⟨fun a => removals (actions v a) h,r⟩
  have ha : 1 ≤ f.amount ∧ f.amount ≤ E.length := by
    unfold Inventory.amount
    dsimp only [f]
    rw [hr]
    exact hv.amount hc.sized
  refine ⟨⟨y,l⟩,f,⟨fun a => (hy a).2,hp⟩,ha.1,ha.2.trans
    (hc.sized.budget.trans (by omega)),?_,fun a => (hy a).1⟩
  funext j
  simp only [Inventory.obs,f,ho,Pi.zero_apply]
  exact hv.observed j

theorem table (he : E.Sized d) (hg : ∀ a, (D a).Bounded (k+1) E.edge)
    (ha : ∀ i u, u ∈ W.extra → (A i u).natAbs ≤ E.edge)
    (hv : ∀ a, (D a).valid (W.word a) (V a)) (hh : ∀ a, (D a).high (W.word a) E.top) :
    ∃ Y b, Table E k (W.amount+1) D A W V Y b := by
  choose Y hy using fun a => chain he (hg a) (hv a) (hh a) le_rfl
  obtain ⟨b,hb⟩ := extras ha (E.requests*E.copies)
  refine ⟨Y,b,he,Nat.succ_pos _,?_,hy,hb⟩
  intro a
  have hl : (W.word a).length ≤ W.amount :=
    (single_le_sum (f := fun a => (W.word a).length)
      (fun _ _ => Nat.zero_le _) (mem_univ a)).trans (Nat.le_add_right ..)
  exact (Nat.lt_succ_of_le hl).trans_le (Nat.le_mul_of_pos_right _ he.pos)

theorem band_edit : BandEdit := by
  intro d I K U _ _ E k C D A W V hp he hg ha hv hh hf hn
  obtain ⟨Y,b,hc⟩ := table he.sized hg ha hv hh
  obtain ⟨v,hv'⟩ := hc.jobs (hc.request hp he hf hn)
  exact (hc.edit hv').mono (he.sized.required _).2.2.1

end VASS.Ordinary.Travel.Pricing.Tiles
