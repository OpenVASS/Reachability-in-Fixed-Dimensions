import Proofs.Upper.Junction.Pieces

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

abbrev Key (G : List (Arc d)) (Q : ℕ) :=
  Option (↥(G.map Arc.src).toFinset × Fin d × Fin d × Fin (Q+1) × Fin (Q+1))

namespace Key

def Names (x y : Config d) : Key G Q → Prop
  | none => y = x
  | some (p,i,j,a,b) =>
      Live G i ∧ ¬Parallel G i j ∧ y.pc = p.val ∧ y.stock i = a.val ∧ y.stock j = b.val

theorem give (s : Trace.Active (piece G x Q M)) :
    ∃ k : Key G Q, Names x s.val k := by
  obtain ⟨_,_,_,h,hp,_⟩ := s.property
  rcases h with h|⟨i,j,hi,_,he,h₁,h₂⟩
  · exact ⟨none,h⟩
  · exact ⟨some (⟨_,hp⟩,i,j,⟨_,Nat.lt_succ_of_le h₁⟩,⟨_,Nat.lt_succ_of_le h₂⟩),
      hi,he,rfl,rfl,rfl⟩

theorem unique (hg : cycleRank G ≤ 2) (hy : Located G x y) (hz : Located G x z) {k : Key G Q}
    (h : Names x y k) (g : Names x z k) : y = z := by
  rcases k with _ | ⟨p,i,j,a,b⟩
  · exact Eq.trans (show y = x from h) (Eq.symm g)
  · obtain ⟨hi,he,hp,ha,hb⟩ := h
    obtain ⟨_,_,hp',ha',hb'⟩ := g
    exact equal_at hg hi he hy hz (hp.trans hp'.symm) (ha.trans ha'.symm) (hb.trans hb'.symm)

def bound (d L Q : ℕ) := L*(d*(d*((Q+1)*(Q+1))))+1

theorem card (hl : G.length ≤ L) : Fintype.card (Key G Q) ≤ bound d L Q := by
  simp only [Key,Fintype.card_option,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,bound]
  have h : (G.map Arc.src).toFinset.card ≤ G.length := by
    simpa using List.toFinset_card_le (G.map Arc.src)
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (h.trans hl))

theorem trim {l : List Unit} (hg : cycleRank G ≤ 2) (hl : G.length ≤ L)
    (h : Trace (piece G x Q M) y l z) :
    ∃ w, Trace (piece G x Q M) y w z ∧ w.length ≤ bound d L Q := by
  classical
  choose name hn using (give (G := G) (Q := Q) (M := M) (x := x))
  have loc (s : Trace.Active (piece G x Q M)) : Located G x s.val := by
    obtain ⟨_,_,h,_⟩ := s.property
    exact h
  have hinj : Function.Injective name := by
    intro a b he
    exact Subtype.ext (unique hg (loc a) (loc b) (hn a) (he.symm ▸ hn b))
  obtain ⟨u,hu,hl'⟩ := h.trim name hinj
  exact ⟨u,hu,hl'.trans (card hl)⟩

end Key
end VASS.Ordinary.Raw.Plane
