import Statements.Bounded
import Proofs.Upper.Box.Slacks
import Proofs.Upper.Graph.Catalogue
import Proofs.Upper.Measure

/-! Replace the existential weights by bounded weights with the same
orientation. The system has one inequality for each simple cycle. -/

namespace VASS.Ordinary

variable {d : ℕ} {G : List (Arc d)} {w : List (Arc d)}

theorem effect_bound (hw : w ⊆ G) (i : Fin d) (M : ℕ)
    (h : ∀ a ∈ G, (a.change i).natAbs ≤ M) :
    (effect w i).natAbs ≤ w.length * M := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.cons_subset.mp hw
    rw [effect_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ M]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h _ ha) (ih hw))

theorem Instance.cycle_bound (A : Instance d) (hw : SimpleCycle A.graph w) (i : Fin d) :
    (effect w i).natAbs ≤ A.size*2^A.size := by
  obtain ⟨p,hp⟩ := hw.1
  exact (effect_bound hp.subset i _ (fun _ e => (A.change_lt e i).le)).trans
    (Nat.mul_le_mul_right _ (hw.length_le.trans A.count_le))

theorem cycle_list (G : List (Arc d)) :
    ∃ L : List (List (Arc d)), L.length ≤ (G.length+1)^G.length ∧
      ∀ w, w ∈ L ↔ SimpleCycle G w := by
  classical
  refine ⟨(words G G.length).filter fun w => decide (SimpleCycle G w),
    (List.length_filter_le ..).trans (words_length ..),?_⟩
  intro w
  simp only [List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  intro h
  obtain ⟨p,hp⟩ := h.1
  exact words_mem _ _ _ hp.subset h.length_le

def cycleRow (neg : Bool) (w : List (Arc d)) : Row d :=
  fun i => if neg then -effect w i else effect w i

theorem cycleRow_read (neg : Bool) (w : List (Arc d)) (f : Fin d → ℕ) :
    Linear.read (cycleRow neg w) f = cost (signed neg f) w := by
  cases neg <;> simp [Linear.read,cycleRow,cost,pairing,signed,mul_comm]

namespace Price
def count (s : ℕ) := (s+1)^s
def weight (s : ℕ) := Linear.box (s+count s) (count s) (s*2^s+1)
end Price

theorem Controlled.small {A : Instance d} {i : Fin d} (h : Controlled A.graph i) :
    ∃ (neg : Bool) (f : Fin d → ℕ), 0 < f i ∧ CycleNonnegative A.graph (signed neg f) ∧
      Linear.Bounded (Price.weight A.size) f := by
  obtain ⟨neg,f,hf,hn⟩ := h
  obtain ⟨L,hl,he⟩ := cycle_list A.graph
  let R := fun (j : Fin L.length) => cycleRow neg (L.get j)
  have hs (j) := (he _).mp (L.get_mem j)
  have hb : Linear.Fits (A.size * 2^A.size + 1) R := by
    intro j k
    have ht := Nat.le_succ_of_le (A.cycle_bound (hs j) k)
    cases neg <;> simpa [R,cycleRow] using ht
  have hp : ∀ j, 0 ≤ Linear.read (R j) f := by
    intro j
    dsimp only [R]
    rw [cycleRow_read]
    exact hn _ (hs j)
  obtain ⟨g,hg,hi,hb'⟩ := Linear.small_inequalities hb (Nat.succ_pos _) f hp i hf
  refine ⟨neg,g,hi,?_,?_⟩
  · intro w hw
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((he w).mpr hw)
    rw [← cycleRow_read]
    exact hg j
  · have hc : L.length ≤ Price.count A.size := hl.trans
      ((Nat.pow_le_pow_left (Nat.succ_le_succ A.count_le) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) A.count_le))
    rw [Fintype.card_fin,Fintype.card_fin] at hb'
    exact hb'.mono (Linear.box_mono (Nat.add_le_add A.width_le hc) hc le_rfl)

end VASS.Ordinary
