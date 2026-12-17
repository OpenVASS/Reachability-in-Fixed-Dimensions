import Proofs.Upper.Rounds.Effort

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g b : List (Arc d)} {cs : List (List (Arc d))}


theorem protected_effort (h : effort w ≤ A) : Protected S A w := by
  rintro u v rfl i _
  rw [effort_append] at h
  have := effect_effort u i
  change 0 ≤ (A : ℤ) + effect u i
  omega

theorem Protected.mono (h : Protected S A w) (ha : A ≤ B) : Protected S B w :=
  Legal.increase h (fun _ _ => Int.ofNat_le.mpr ha)

theorem Protected.union (h : Protected S A w) (g : Protected U A w) :
    Protected (S ∪ U) A w := by
  intro u v e i hi
  exact (Finset.mem_union.mp hi).elim (h u v e i) (g u v e i)

theorem Protected.bind (h : Protected S A u) (g : Protected S B v) (ha : A ≤ D)
    (hb : ∀ i ∈ S, (B : ℤ) ≤ D + effect u i) : Protected S D (u ++ v) :=
  Legal.append (h.mono ha) (Legal.increase g hb)

theorem Protected.add (h : Protected S A u) (g : Protected S B v) :
    Protected S (A+B) (u ++ v) := by
  apply h.bind g (Nat.le_add_right _ _)
  intro i hi
  have := Legal.finish h i hi
  omega

theorem Protected.repeat (h : Protected S A w) (hz : Restores S w) (n : ℕ) :
    Protected S A (copies w n) :=
  Legal.copies h (fun _ hi => (hz _ hi).ge) n

theorem interleave (u v w t : List (Arc d)) :
    (u ++ v ++ (w ++ t)).Perm (u ++ w ++ (v ++ t)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc ..).append_left u

namespace CopiesAt

theorem mono (h : CopiesAt G p g w k A) (ha : A ≤ B) :
    CopiesAt G p g w k B := by
  obtain ⟨u,hu,he⟩ := h.inventory
  exact ⟨h.walk,u,hu.trans ha,he⟩

theorem nil (G : List (Arc d)) (p : ℕ) (g : List (Arc d)) (A : ℕ) :
    CopiesAt G p g [] 0 A := ⟨.nil _,[],Nat.zero_le _,.refl _⟩

theorem price (h : CopiesAt G p g w k A) : effort w ≤ k*effort g + A := by
  obtain ⟨u,hu,he⟩ := h.inventory
  rw [effort_perm he,effort_append,effort_copies]
  exact Nat.add_le_add_left hu _

theorem error (h : CopiesAt G p g w k A) (i : Fin d) :
    (effect w i - k * effect g i).natAbs ≤ A := by
  obtain ⟨u,hu,he⟩ := h.inventory
  rw [effect_perm he,effect_append,effect_copies,add_sub_cancel_left]
  exact (effect_effort _ _).trans hu

theorem reset (h : CopiesAt G p g w k A) (hz : effect g i = 0) :
    0 ≤ (A : ℤ) + effect w i := by
  have := h.error i
  rw [hz,mul_zero,sub_zero] at this
  omega

theorem gain (h : CopiesAt G p g w k A) (hz : 0 < effect g i) :
    (k : ℤ) ≤ A + effect w i := by
  have := h.error i
  have := le_mul_of_one_le_right (Int.natCast_nonneg k) (show 1 ≤ effect g i from hz)
  omega

theorem append (h : CopiesAt G p g u k A) (e : CopiesAt G p g v n B) :
    CopiesAt G p g (u ++ v) (k+n) (A+B) := by
  obtain ⟨s,hs,he⟩ := h.inventory
  obtain ⟨t,ht,hf⟩ := e.inventory
  refine ⟨h.walk.append e.walk,s ++ t,by rw [effort_append];exact Nat.add_le_add hs ht,?_⟩
  rw [copies_add]
  exact (he.append hf).trans (interleave ..)

theorem sequence (h : CopiesAt G p g u k A) (e : CopiesAt G p b v k B) :
    CopiesAt G p (g ++ b) (u ++ v) k (A+B) := by
  obtain ⟨s,hs,he⟩ := h.inventory
  obtain ⟨t,ht,hf⟩ := e.inventory
  refine ⟨h.walk.append e.walk,s ++ t,by rw [effort_append];exact Nat.add_le_add hs ht,?_⟩
  exact ((he.append hf).trans (interleave ..)).trans ((copies_append ..).symm.append_right _)

end CopiesAt
end VASS.Ordinary.Travel
