import Proofs.Upper.Visits.Values

namespace VASS.Linear.Ordered.Visits

variable {X J T : Type} {d s c M : ℕ} {V : Visits X J T d s c}
    [Fintype X] {w : X → ℝ} {n : Fin s → Fin c → ℝ} {z : Fin (s+1) → Stock d} {R : ℝ}

omit [Fintype X] in
theorem pack_nonneg (hw : ∀ i, 0 ≤ w i) (hn : ∀ k a, 0 ≤ n k a) (hz : ∀ j i, 0 ≤ z j i) :
    ∀ i, 0 ≤ pack w n z i := by
  rintro (x | ⟨k,a⟩ | ⟨j,i⟩)
  · exact hw x
  · exact hn k a
  · exact hz j i

theorem pack_weak (hn : ∀ k a, 0 ≤ n k a) (hz : ∀ j i, 0 ≤ z j i) :
    ∀ t, 0 ≤ evaluate (V.outputs t) (pack 0 n z) := by
  rintro (t | ⟨k,a⟩ | ⟨j,i⟩)
  · rw [side,evaluate_zero]
  · rw [count];exact hn k a
  · rw [stock];exact hz j i.val

theorem pack_positive (hx : Positive V.O w) (hn : ∀ k a, 0 < n k a)
    (hz : ∀ j, Available V.active (z j)) :
    Positive V.outputs (pack w n z) := by
  refine ⟨pack_nonneg hx.1 (fun k a => (hn _ _).le) (fun j => (hz j).1),?_⟩
  rintro (t | ⟨k,a⟩ | ⟨j,i⟩)
  · rw [side];exact hx.2 t
  · rw [count];exact hn k a
  · rw [stock];exact (hz j).2 i.val i.property

theorem Design.approximate (h : V.Design w n z R) :
    Approximate V.equations V.outputs (pack w n z) R := by
  refine ⟨pack_nonneg h.exterior.1 h.counts h.stocks,?_,?_⟩
  · rintro (j | i | i | ⟨k,i⟩)
    · rw [outer];exact h.exterior.2.1 j
    · rw [Visits.start];exact h.start i
    · rw [Visits.finish];exact h.finish i
    · rw [balance];exact h.balances k i
  · rintro (t | ⟨k,a⟩ | ⟨j,i⟩)
    · rw [side];exact h.exterior.2.2 t
    · rw [count];exact (neg_nonpos.mpr h.nonneg).trans (h.counts k a)
    · rw [stock];exact (neg_nonpos.mpr h.nonneg).trans (h.stocks j i.val)

theorem zero_cut (hw : ∀ i, 0 ≤ w i) : Cut V.O w 0 :=
  ⟨fun i => ⟨le_rfl, hw i⟩,fun _ => .inl (evaluate_zero _)⟩

theorem Design.cut (h : V.Design w n z R) {u : X → ℝ} {b : Fin s → Fin c → ℝ}
    {y : Fin (s+1) → Stock d} (hu : Cut V.O w u)
    (hb : ∀ k, b k = 0 ∨ b k = n k) (hy : ∀ j, y j = 0 ∨ y j = z j) :
    Cut V.outputs (pack w n z) (pack u b y) := by
  constructor
  · rintro (x | ⟨k,a⟩ | ⟨j,i⟩)
    · exact hu.1 x
    · change 0 ≤ b k a ∧ b k a ≤ n k a
      rcases hb k with e | e <;> simp [e,h.counts]
    · change 0 ≤ y j i ∧ y j i ≤ z j i
      rcases hy j with e | e <;> simp [e,h.stocks]
  · rintro (t | ⟨k,a⟩ | ⟨j,i⟩)
    · rw [side,side];exact hu.2 t
    · rw [count,count];rcases hb k with e | e <;> simp [e]
    · rw [stock,stock];rcases hy j with e | e <;> simp [e]

end VASS.Linear.Ordered.Visits
