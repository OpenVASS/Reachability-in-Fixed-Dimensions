import Proofs.Upper.BandJobs.Native

/-! Translate the entire request without changing any named date,
stock equation or observation equation. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}
    {Z : Action d} {Jb : Job d K I} {v : List (Job d K I)} {u : Index h Y b}

theorem map_request {α β : Type} {T : ℕ → Finset K} {f : α → Move K I}
    {g : β → Move K I} {xs : List α} (hw : Request h T f xs)
    (z : α → β) (he : ∀ a, g (z a) = f a) : Request h T g (xs.map z) := by
  refine ⟨by simpa using hw.positive,?_,?_,?_⟩
  · intro i
    simpa only [List.map_map,Function.comp_def,he] using hw.final i
  · intro j
    simpa only [List.map_map,Function.comp_def,he] using hw.observed j
  intro t ht i hi
  simpa only [debit,List.map_map,Function.comp_def,he] using hw.tested t ht i hi

theorem omit_move (Y : K → ℕ → Place d) (D : K → Shorten.Slot d I)
    (c : I → ℤ) (f : (columnLot K d c).Removal R) :
    Job.move D Y (.omit c f.erased.length) = f.move := by
  have hs : f.move.stock = 0 := by
    funext i
    simp [Lot.Removal.move,columnLot,makeLot]
  have ho : f.move.obs = fun j => f.erased.length * c j := by
    funext j
    simp [Lot.Removal.move,columnLot,makeLot,reading,List.map_const']
  change Move.mk 0 0 _ = Move.mk 0 f.move.stock f.move.obs
  rw [hs,ho]

variable [Fintype I] [Fintype K]

omit [Fintype K] in
theorem Table.decode (hc : Table E k h D A W V Y b)
    (f : Choice (lots h D Y b) E.copies) :
    ∃ z, Job.Valid E h D Y b z ∧ Job.move D Y z = Edits.move (lots h D Y b) E.copies f := by
  rcases f with ⟨⟨a,t,u⟩|u,f⟩
  · exact hc.substitution t.isLt (offered _ u) f
  have hn := f.length
  change f.erased.length ≤ f.copiesUsed * 1 at hn
  rw [Nat.mul_one] at hn
  exact ⟨.omit (b.get u) f.erased.length,⟨b.get_mem _,List.length_pos_of_ne_nil f.positive,
    hn.trans f.high⟩,omit_move Y D (b.get u) f⟩

theorem Table.jobs (hc : Table E k h D A W V Y b)
    (hs : Selected h (sites Y) (lots h D Y b) E.copies E.requests) :
    ∃ v, Jobs E h D Y b v := by
  obtain ⟨w,hn,hw⟩ := hs
  choose z hz he using hc.decode
  refine ⟨w.map z,by simpa using hn,?_,map_request hw z he⟩
  intro y hy
  obtain ⟨x,-,rfl⟩ := List.mem_map.mp hy
  exact hz x

theorem band_jobs : BandJobs := by
  intro d I K U _ _ E k h D A W V Y b hc
  exact hc.jobs

end VASS.Ordinary.Travel.Pricing.Tiles
