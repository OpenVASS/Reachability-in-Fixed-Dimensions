import Proofs.Upper.SelectionBands.Batch

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d r k p q a b L U B N V E X Y h n c z : ℕ} {Z : ScanTask d}
    {R : ℕ → ℕ} {A : Middle d} {I : Type} [Fintype I] {Zs : I → ScanTask d}

open Budget Function

namespace ScanTask

theorem overhead (b c z : ℕ) :
    ∃ v, ∀ L Y, L ≤ Y →
      L+(Y+L)+(Y+L)+b ≤ elementary v Y ∧
      elementary z Y ≤ elementary v Y ∧ elementary c (Mixed.size L Y) ≤ elementary v Y := by
  have e := elementary_start (id : ℕ → ℕ)
  have f := e.add e
  have h := ((e.add f).add f).add (.const b)
  obtain ⟨v,hv⟩ := (h.add (e.elementary z)).add ((f.add (e.mul e)).elementary c)
  refine ⟨v,fun L Y hl => ?_⟩
  have h' : Y+(Y+Y)+(Y+Y)+b + elementary z Y + elementary c (Mixed.size Y Y) ≤
      elementary v Y := hv Y
  have hs : Mixed.size L Y ≤ Mixed.size Y Y :=
    Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul_right _ hl)
  have := elementary_mono c hs
  omega

theorem allowance_step (b c z : ℕ) :
    ∃ a, ∀ L r k Y, 2 ≤ r → 1 ≤ k → L ≤ Y → a ≤ Y →
      let T := (F r)^[a*k] Y
      Y < T ∧ selectionCost b r k (L+(Y+L)+(Y+L)) ≤ T ∧
      ∃ M, Y ≤ M ∧ elementary z Y ≤ M ∧ selectionCost b r k (L+Y) ≤ M ∧
        elementary c (Mixed.size L M) ≤ T := by
  obtain ⟨v,hv⟩ := overhead b c z
  refine ⟨b+(v+2)+(v+2),?_⟩
  intro L r k Y hr hk hl hy T
  let M := (F r)^[b*k+(v+2)] Y
  have hm : Y ≤ M := grow ..
  have h₀ := plain_paid (t := Y) hr (by omega : v ≤ Y) (le_refl _) (le_refl Y) le_rfl
  have h₁ : (F r)^[v+2] M ≤ T := by
    unfold M T
    rw [← iterate_add_apply,Nat.add_comm (v+2),Nat.add_mul _ (v+2),Nat.add_mul _ (v+2)]
    have h := Nat.le_mul_of_pos_right (v+2) hk
    exact iter_both (le_refl r) (Nat.add_le_add (Nat.add_le_add_left h _) h) le_rfl
  have ht := (grow r (v+2) M).trans h₁
  obtain ⟨hp,he,_⟩ := hv L Y hl
  have h₂ : selectionCost b r k (L+(Y+L)+(Y+L)) ≤ M := by
    unfold selectionCost M
    rw [iterate_add_apply]
    exact iter_both (le_refl r) le_rfl (hp.trans h₀)
  have h₃ := (selectionCost.mono (le_refl b) (le_refl r) (le_refl k)
    (by omega : L+Y ≤ L+(Y+L)+(Y+L))).trans h₂
  have h₄ : elementary z Y ≤ M :=
    (he.trans h₀).trans (iter_both (le_refl r) (Nat.le_add_left ..) le_rfl)
  refine ⟨?_,h₂.trans ht,M,hm,h₄,h₃,?_⟩
  · exact (F_ge r Y).trans ((iterate_nat_le (le_F r) (by omega : 1 ≤ b*k+(v+2)) Y).trans ht)
  exact (plain_paid hr (by omega : v ≤ M) (hv L M (hl.trans hm)).2.2 le_rfl le_rfl).trans h₁

end ScanTask
end VASS.Ordinary.Raw.Terminal
