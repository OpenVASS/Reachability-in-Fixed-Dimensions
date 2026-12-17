import Statements.MixedScan
import Proofs.Upper.PlacedStops.Theorem
import Proofs.Upper.SelectedSide.Side

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}

variable {I : Type} {R : I → Site d} {C : CheckList d} {H N X : ℕ} {α : Stock d}
  {Z : MovementPlan d} {cs : List (Chunk d)} {m : List (MovementPlan d)}
  {l : List (Slice d)} {P : Slice d}

def Chunk.target (A : Chunk d) : Row d := fun i =>
  if i ∈ A.after then A.finish.stock i else 0

theorem Chunk.Good.target (ha : A.Good G s h U) (i : Fin d) :
    A.target i ≤ (s : ℤ) := by
  rw [Chunk.target]
  split
  · exact Int.ofNat_le.mpr (ha.small i ‹_› _ [] _ (List.append_nil _).symm ha.run)
  exact Int.natCast_nonneg _

namespace CheckList

def slice (C : CheckList d) (A : Chunk d) : Slice d :=
  ⟨⟨C.graph,C.project,C.start,C.finish,A.waiting,A.opened,marking A.start,A.target,C.script⟩,
    C.site⟩

theorem Printed.listed (hc : C.Printed G x w y t D S) (hj : j ∈ marks C.script) : C.site j ∈ t := by
  rw [← hc.sites]
  exact List.mem_map_of_mem hj

theorem Printed.times (hc : C.Printed G x w y t D S) : (marks C.script).length = t.length := by
  rw [← hc.sites,List.length_map]

theorem Released.relaxed (hc : C.Released G A w t D S H) :
    Relaxed C.graph C.start C.finish A.waiting A.opened (marking A.start) A.target
      (bare C.script) H := by
  have ht := hc.compare
  refine ⟨ht.walk,ht.inside,ht.hits,ht.legal,?_⟩
  intro i hi hn
  apply le_trans _ (ht.small i hi hn)
  rw [Chunk.target]
  split
  · exact le_rfl
  exact Int.natCast_nonneg _

end CheckList
end VASS.Ordinary.Raw.Terminal
