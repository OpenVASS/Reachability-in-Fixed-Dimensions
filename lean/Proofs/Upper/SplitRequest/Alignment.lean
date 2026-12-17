import Statements.SectionRequest
import Proofs.Upper.SupplyStock.Gain

/-! Cut aligned visits and residual lists at the same old boundaries.
A pooled movement of the new visit is admitted by the original letter. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K E L k : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t f g : List (Stock d)}
    {C : Visit d P} {cs ds es us vs : List (Visit d P)} {α : ℝ}

theorem cut_pairs {U V : Type} {F : U → V → Prop} {s t : List U} {v : List V}
    (h : List.Forall₂ F (s++t) v) :
    ∃ l r, v=l++r ∧ List.Forall₂ F s l ∧ List.Forall₂ F t r := by
  have hh : List.Forall₂ (flip F) v (s++t) := List.Forall₂.flip h
  exact ⟨_,_,(List.take_append_drop s.length v).symm,
    List.Forall₂.flip (List.forall₂_take_append _ _ _ hh),
    List.Forall₂.flip (List.forall₂_drop_append _ _ _ hh)⟩

theorem Aligned.length (h : Aligned cs ds) : cs.length = ds.length :=
  List.Forall₂.length_eq h

theorem Aligned.visits (h : Aligned cs ds) (hc : Visits G A a b cs)
    (hd : ∀ C ∈ ds, C.Valid G A) : Visits G A a b ds := by
  induction hc generalizing ds with
  | nil =>
    cases h
    exact .nil _
  | @cons C b cs _ _ ih =>
    cases h with
    | cons hD ht =>
      obtain ⟨h₁,h₂,_⟩ := hD
      have hv := ih ht (fun _ hu => hd _ (List.mem_cons_of_mem _ hu))
      rw [h₂] at hv
      rw [h₁]
      exact .cons (hd _ List.mem_cons_self) hv

theorem Aligned.pooled (h : Aligned cs ds) (hd : Visits G A a b ds) :
    Assigned Visit.letter Letter.generates cs (Retain.pooled ds) := by
  have hm : ∀ C ∈ ds, C.Valid G A := fun C hc => (hd.mem hc).2.2
  clear hd
  induction h with
  | nil => exact .nil
  | cons hD _ ih =>
    refine .cons ?_ (ih (fun _ h => hm _ (List.mem_cons_of_mem _ h)))
    rw [hD.2.2]
    exact (hm _ List.mem_cons_self).admits

end VASS.Ordinary.Raw.Terminal.Retain
