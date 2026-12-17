import Proofs.Upper.ResidueStops.Ordered

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}

variable {I : Type} {R : I → Site d} {C : CheckList d} {H N X : ℕ} {α : Stock d}
  {Z : MovementPlan d} {cs : List (Chunk d)} {m : List (MovementPlan d)}
  {l : List (Slice d)} {P : Slice d}

theorem Sweep.entry (hs : Sweep G s h U W x w y cs) : ∀ i ∈ W, x.stock i ≤ s := by
  cases hs with
  | nil => simp
  | cons ha _ => exact ha.entry

theorem licensed_proposal : LicensedProposal := by
  intro I d G J W R x y w cs m s h U L B N H S D hj hd hb hp hn hv hS hh hs ht hR
  obtain ⟨l,hl⟩ := CheckList.order hs hj hp hn hv hS hh ht.parts ht.placed
    (ht.count.trans hb) ht.tests hR
  have hc : cs.length ≤ s :=
    hs.length.trans ((show W.card ≤ d by simpa using Finset.card_le_univ W).trans hd)
  refine ⟨l,?_,hs.entry,hl.route,hl.design,?_,?_⟩
  · rw [hl.count,← ht.parts,List.length_map] at *
    exact hc
  · intro i
    rw [hl.total]
    exact ht.finish i
  · exact hl.ref

theorem staged_proposal : StagedProposal := by
  intro I d G J W R x y w cs m s h U L B N H S D hj hd hb hp hn hv hS hh hs ht hR
  exact licensed_proposal _ _ _ R _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hj hd hb hp hn hv hS hh hs (ht.licensed hs) hR

theorem side_proposal : SideProposal := by
  intro I d G J W R x y w cs m s h U L B N H S D hj hd hb hp hn hv hS hh hs ht hR
  exact staged_proposal _ _ _ R _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hj hd hb hp hn hv hS hh hs (ht.staged hs) hR

end VASS.Ordinary.Raw.Terminal
