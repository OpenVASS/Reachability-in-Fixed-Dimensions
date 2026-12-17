import Proofs.Upper.SideFloor.Theorem
import Proofs.Upper.StockService.Targets

/-! The floor applies at arbitrary cuts of a word of visits. Its
hypothesis on movements follows from validity of the original visits. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L c : ℕ} {A B : ℝ} {b : Stock d}


open Retain Outer

variable {G : List (Arc d)} {C : Chunk d} {P a e : ℕ} {cs : List (Visit d P)}

theorem silent_visits (hg : cycleSpace G ≤ H) (hc : Visits G C a e cs) :
    ∀ z ∈ moves cs, z ∈ silentSpace H C.waiting := by
  induction hc with
  | nil => simp [moves]
  | @cons D j ds hd _ ih =>
    intro z hz
    have h : z ∈ D.moves ++ moves ds := hz
    exact (List.mem_append.mp h).elim (silent_offers hg hd.source z) (ih z)

theorem visit_floor : VisitFloor := by
  obtain ⟨c,hc⟩ := side_floor
  refine ⟨c,?_⟩
  intro d L P a e G C H T S x cs A K B hs hu hr hb hx hg hv hp hf hl
  exact hc H C.waiting T S x (moves cs) A hs hu hr hb hx
    (silent_visits hg hv) hp hf hl

theorem at_visit_cut {us vs : List (Visit d P)} {D : Visit d P}
    (he : cs = us ++ D::vs) (hu : u <+: D.moves)
    (h : ∀ v, v <+: moves cs → ∀ i ∈ T \ S, B ≤ x i + v.sum i) :
    ∀ i ∈ T \ S, B ≤ (x+(moves us).sum) i + u.sum i := by
  have hq : moves us ++ u <+: moves cs := by
    rw [he,show moves (us ++ D :: vs) = moves us ++ (D.moves ++ moves vs) by
      simp [moves]]
    exact (List.prefix_append_right_inj _).mpr (List.prefix_append_of_prefix hu)
  intro i hi
  simpa only [List.sum_append,Pi.add_apply,add_assoc] using h _ hq i hi

end VASS.Ordinary.Raw.Terminal.Redemption
