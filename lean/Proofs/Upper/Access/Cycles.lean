import Statements.Inventory
import Proofs.Upper.Graph.Erase
import Proofs.Upper.Graph.Effects

/-! Bounded control transfers and repeated closed walks. -/

namespace VASS.Ordinary

variable {d : ℕ} {G : List (Arc d)} {p q : ℕ} {w : List (Arc d)}

@[simp] theorem copies_zero (w : List (Arc d)) : copies w 0 = [] := rfl

theorem copies_succ (w : List (Arc d)) (n : ℕ) : copies w (n+1) = w ++ copies w n := by
  rw [copies,copies,List.replicate_succ,List.flatten_cons]

@[simp] theorem copies_length (w : List (Arc d)) (n : ℕ) :
    (copies w n).length = n*w.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

@[simp] theorem effect_copies (w : List (Arc d)) (n : ℕ) (i : Fin d) :
    effect (copies w n) i = (n : ℤ) * effect w i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [copies_succ,effect_append,ih,Int.natCast_succ,add_mul,one_mul,add_comm]

theorem Walk.copies (h : Walk G p w p) (n : ℕ) : Walk G p (Ordinary.copies w n) p := by
  induction n with
  | zero => exact .nil _
  | succ n ih => rw [copies_succ]; exact h.append ih

theorem ReachControl.simple (h : ReachControl G p q) :
    ∃ u, Walk G p u q ∧ u.length ≤ G.length := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨u,_,hu,hs,_⟩ := cycle_erasure _ _ _ _ hw
  exact ⟨u,hu,hu.length_le hs.of_append_left⟩

theorem ReachControl.short (h : ReachControl G p q) {Q : Finset ℕ}
    (hq : ∀ a ∈ G, a.src ∈ Q) : ∃ u, Walk G p u q ∧ u.length ≤ Q.card := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨u,_,hu,hs,_⟩ := cycle_erasure _ _ _ _ hw
  refine ⟨u,hu,?_⟩
  rw [← List.length_map (f := Arc.src) (as := u),← List.toFinset_card_of_nodup hs.of_append_left]
  apply Finset.card_le_card
  intro s he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact hq a (hu.subset ha)

theorem Instance.traffic {A : Instance d} (h : A.stronglyConnected)
    (hp : A.control p) (hq : A.control q) : ReachControl A.graph p q := by
  have g := h p q hp hq
  clear hp hq
  induction g with
  | refl => exact ⟨[],.nil _⟩
  | tail _ he ih =>
    obtain ⟨a,ha,rfl,rfl⟩ := he
    exact ih.trans ⟨_,Walk.single ha⟩

end VASS.Ordinary
