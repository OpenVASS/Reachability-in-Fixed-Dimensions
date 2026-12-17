import Statements.ResidueStops
import Proofs.Upper.TimedSites.Plan
import Proofs.Upper.Access.Residue

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}

namespace Register

open Access
noncomputable section

variable {hd : 0 < D} {g : Digits d D}

def key (g : Digits d D) := ((Fintype.equivFin _ ) g).val
def pack (p : ℕ) (g : Digits d D) := Nat.pair p (key g)
def original (p : ℕ) := (Nat.unpair p).1

def state (d : ℕ) (hd : 0 < D) (p : ℕ) : Digits d D :=
  letI : Nonempty (Digits d D) := ⟨fun _ => ⟨0,hd⟩⟩
  Function.invFun key (Nat.unpair p).2

@[simp] theorem original_pack (p : ℕ) (g : Digits d D) :
    original (pack p g) = p := by simp [pack,original]

theorem key_inj : Function.Injective (key (d := d) (D := D)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

@[simp] theorem state_pack (hd : 0 < D) (p : ℕ) (g : Digits d D) :
    state d hd (pack p g) = g := by
  simp only [state,pack,Nat.unpair_pair]
  letI : Nonempty (Digits d D) := ⟨g⟩
  exact Function.leftInverse_invFun key_inj g

def shift (hd : 0 < D) (a : Arc d) (g : Digits d D) (i : Fin d) :=
  digit hd ((g i).val + a.change i)

def edge (hd : 0 < D) (a : Arc d) (g : Digits d D) : Arc d :=
  ⟨pack a.src g,pack a.dst (shift hd a g),a.change⟩

def graph (G : List (Arc d)) (hd : 0 < D) :=
  G.flatMap fun a => (Finset.univ : Finset (Digits d D)).toList.map (edge hd a)

theorem length (G : List (Arc d)) (hd : 0 < D) :
    (graph G hd).length = G.length * D^d := by
  simp [graph,List.length_flatMap,Digits]

theorem contains (ha : a ∈ G) (hd : 0 < D) (g : Digits d D) :
    edge hd a g ∈ graph G hd :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ g))⟩

theorem proj (hd : 0 < D) (a : Arc d) (g : Digits d D) :
    projectArc original (edge hd a g) = a := by
  simp [projectArc,edge]

theorem find (ha : a ∈ graph G hd) :
    ∃ b ∈ G, ∃ g : Digits d D, edge hd b g = a := by
  obtain ⟨b,hb,hg⟩ := List.mem_flatMap.mp ha
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨_,hb,_,rfl⟩

theorem project (ha : a ∈ graph G hd) : projectArc original a ∈ G := by
  obtain ⟨b,hb,g,rfl⟩ := find ha
  rwa [proj]

end
end Register
end VASS.Ordinary.Raw.Terminal
