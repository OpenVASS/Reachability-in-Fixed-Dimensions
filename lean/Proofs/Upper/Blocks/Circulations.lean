import Proofs.Upper.Blocks.Cube
import Proofs.Upper.Euler.Legal

namespace VASS.Ordinary

variable {d p q r n m V : ℕ} {G P Q t u v w g : List (Arc d)} {a : Arc d}
    {S : Finset (Fin d)} {x y : Row d}
variable {L M B : ℕ} {cs : List (List (Arc d))}

theorem length_flatten {α : Type} {l : List (List α)}
    (h : ∀ b ∈ l, b.length ≤ B) : l.flatten.length ≤ l.length * B := by
  rw [List.length_flatten]
  simpa using (l.map List.length).sum_le_card_nsmul B (by simpa using h)

theorem effect_flatten (cs : List (List (Arc d))) (i : Fin d) :
    effect cs.flatten i = (cs.map fun c => effect c i).sum := by
  induction cs <;> simp [effect_append, *]

theorem balanced_flatten (h : ∀ b ∈ cs, Balanced b) : Balanced cs.flatten := by
  induction cs with
  | nil => exact .refl _
  | cons b cs ih =>
    rw [List.flatten_cons]
    exact (h b List.mem_cons_self).append (ih fun _ e => h _ (List.mem_cons_of_mem _ e))

theorem SimpleCycle.balanced (h : SimpleCycle G w) : Balanced w := by
  obtain ⟨_,hw⟩ := h.1
  exact hw.balanced

theorem SimpleCycle.size (h : SimpleCycle G w) (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (i : Fin d) : (effect w i).natAbs ≤ L*V := by
  obtain ⟨_,hw⟩ := h.1
  exact (effect_bound hw.subset i V (fun _ e => hv _ e i)).trans
    (Nat.mul_le_mul_right _ (h.length_le.trans hl))

def restricted (S : Finset (Fin d)) (w : List (Arc d)) : Row d :=
  fun i => if i ∈ S then effect w i else 0

theorem zero_iff : Restores S cs.flatten ↔
    ∀ i, (cs.map fun c => restricted S c i).sum = 0 := by
  constructor
  · intro h i
    by_cases hi : i ∈ S
    · simpa only [effect_flatten,restricted,if_pos hi] using h i hi
    · simp [restricted,hi]
  · intro h i hi
    simpa only [effect_flatten,restricted,if_pos hi] using h i

theorem Walk.blocks (h : Walk G p w p) (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (hz : Restores S w) :
    ∃ bs : List (List (Arc d)), w.Perm bs.flatten ∧ ∀ b ∈ bs, Block G S (blockSize d L V) b := by
  obtain ⟨cs,hc,hp⟩ := h.cycles
  have hb : ∀ c ∈ cs, ∀ i, (restricted S c i).natAbs ≤ L*V := by
    intro c he i
    unfold restricted
    split
    · exact (hc _ he).size hl hv i
    · simp
  obtain ⟨ps,he,hs⟩ := Linear.zero_sum_partition _ _ _ hb (zero_iff.mp (hz.perm hp))
  refine ⟨ps.map List.flatten,by rw [← List.flatten_flatten];exact hp.trans he.flatten,?_⟩
  intro b hb'
  obtain ⟨l,hb,rfl⟩ := List.mem_map.mp hb'
  have hu (u) (h : u ∈ l) : SimpleCycle G u :=
    hc u (he.symm.subset (List.mem_flatten.mpr ⟨_,hb,h⟩))
  refine ⟨?_,balanced_flatten fun _ h => (hu _ h).balanced,?_,zero_iff.mpr (hs _ hb).2⟩
  · intro a ha
    obtain ⟨u,h',ha⟩ := List.mem_flatten.mp ha
    obtain ⟨_,hw⟩ := (hu _ h').1
    exact hw.subset ha
  · exact (length_flatten (fun _ h => (hu _ h).length_le.trans hl)).trans
      (Nat.mul_le_mul_right _ (hs _ hb).1)

end VASS.Ordinary
