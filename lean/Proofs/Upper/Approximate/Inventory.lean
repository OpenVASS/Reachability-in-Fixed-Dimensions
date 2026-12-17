import Statements.Approximate
import Proofs.Upper.Return.Access
import Proofs.Upper.Blocks.Cover
import Proofs.Upper.Euler.Buffered

namespace VASS.Ordinary.Travel

variable {d p q V L A M B : ℕ} {G H w u v : List (Arc d)} {S F U : Finset (Fin d)}
    {x : Row d} {D : Lift d} {z y : Config d}
variable {C : Finset (Fin d)} {E n m : ℕ} {t g : List (Arc d)}

theorem copies_add (w : List (Arc d)) (n m : ℕ) :
    copies w (n+m) = copies w n ++ copies w m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,copies_succ,copies_succ w n,ih,List.append_assoc]

theorem copies_mul (w : List (Arc d)) (n m : ℕ) :
    copies (copies w m) n = copies w (n*m) := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ,ih,Nat.succ_mul,Nat.add_comm,copies_add]

theorem copies_map (w : List (Arc d)) (f : Arc d → Arc d) (n : ℕ) :
    (copies w n).map f = copies (w.map f) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ,copies_succ,List.map_append,ih]

theorem exchange (v : List (Arc d)) (t b : List (Arc d)) (m N n : ℕ)
    (h : v.Perm (copies (copies t m ++ copies b N) n)) :
    v.Perm (copies b (n*N) ++ copies t (n*m)) := by
  have hp := h.trans (copies_append ..)
  rw [copies_mul,copies_mul] at hp
  exact hp.trans List.perm_append_comm

theorem relabel_block (f : ℕ → ℕ) (h : Block G C B w) :
    Block (G.map (relabel f)) C B (w.map (relabel f)) := by
  refine ⟨List.map_subset _ h.sub,?_,by simpa using h.length,?_⟩
  · unfold Balanced
    rw [List.map_map,List.map_map]
    have hp := List.Perm.map f h.balanced
    rw [List.map_map,List.map_map] at hp
    exact hp
  · intro i hi
    rw [effect_relabel,h.zero _ hi]

theorem multiplier_pos (d L V M E : ℕ) : 0 < multiplier d L V M E :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem small_cost (ht : t.length ≤ liftSize d L V M * pieceSize d L V M) :
    E * (copies t (rounds d L V M E * (2*endSize d L V M+1))).length ≤
      multiplier d L V M E := by
  rw [copies_length,multiplier]
  calc
    _ = rounds d L V M E * (E * ((2*endSize d L V M+1) * t.length)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left E (Nat.mul_le_mul_left _ ht)).trans
      (Nat.le_succ _))

end VASS.Ordinary.Travel
