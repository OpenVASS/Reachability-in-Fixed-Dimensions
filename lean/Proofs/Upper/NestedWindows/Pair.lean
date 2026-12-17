import Proofs.Upper.NestedWindows.Basic

/-! Spend k and l tests successively on the same scale. For the
lower level, monotonicity transports only the first result. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d r j k c f g L M U h p q z a b t s x y l i n N K B : ℕ}
    {P Q W : ℕ → ℕ → Prop} {R : ℕ → ℕ}

namespace NestedWindows

theorem pair (hP : NestedWindows d c r k L h P)
    (hQ : NestedWindows d c r l L h Q) (hs : Stable P) :
    NestedWindows d c r (k+l) L h (fun M H => P M H ∧ Q M H) := by
  induction r generalizing k l L h with
  | zero => rw [NestedWindows] at hP hQ ⊢;exact ⟨hP,hQ⟩
  | succ r ih =>
    cases r with
    | zero => exact one.mpr ⟨one.mp hP,one.mp hQ⟩
    | succ r =>
      rw [NestedWindows] at hP hQ ⊢
      intro R p q z hR hq hw
      rw [Nat.add_assoc] at hw
      obtain ⟨s,t,⟨h₁,h₂,h₃⟩,hs'⟩ := hP R p q (l+z) hR hq hw
      obtain ⟨u,v,⟨h₄,h₅,h₆⟩,hu⟩ := hQ R s t z hR ((hR h₂).trans hq) h₃
      refine ⟨u,v,⟨h₁.trans h₄,h₅.trans h₂,h₆⟩,?_⟩
      have he := selectionCost.mono (le_refl c) (le_refl (r+2)) (le_refl 1)
        (Nat.add_le_add_left (hR h₄) L)
      dsimp only
      rw [Nat.add_mul]
      exact ih (hs'.relax hs le_rfl (Nat.mul_le_mul_left k he) he (hR h₅)) hu

theorem family {ι : Type} (w : List ι) (Z : ι → ℕ → ℕ → Prop)
    (hs : ∀ i ∈ w, Stable (Z i)) (hu : ∀ i ∈ w, NestedWindows d c r k L h (Z i)) :
    NestedWindows d c r (w.length*k) L h (fun M H => ∀ i ∈ w, Z i M H) := by
  induction w with
  | nil =>
    exact fixed (fun _ _ _ _ hi => by cases hi) (fun _ hi => by cases hi)
  | cons a w ih =>
    have ht := ih (fun _ e => hs _ (List.mem_cons_of_mem _ e))
      (fun _ e => hu _ (List.mem_cons_of_mem _ e))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (w.length*k)]
    apply ((hu _ List.mem_cons_self).pair ht (hs _ List.mem_cons_self)).map
    intro M H _ _ g i hi
    rcases List.mem_cons.mp hi with rfl|he
    · exact g.1
    exact g.2 i he

theorem all {ι : Type} [Fintype ι] (Z : ι → ℕ → ℕ → Prop)
    (hs : ∀ i, Stable (Z i)) (hu : ∀ i, NestedWindows d c r k L h (Z i)) :
    NestedWindows d c r (Fintype.card ι*k) L h (fun M H => ∀ i, Z i M H) := by
  classical
  have hh := family (d := d) (c := c) (r := r) (k := k) (L := L) (h := h)
    Finset.univ.toList Z (fun i _ => hs i) (fun i _ => hu i)
  simpa only [Finset.length_toList,Finset.card_univ,Finset.mem_toList,
    Finset.mem_univ,forall_true_left] using hh

end NestedWindows

theorem share_windows : ShareWindows := by
  intro d c r k l L h P Q hs hp hq
  exact hp.pair hq hs

end VASS.Ordinary.Raw.Terminal
