import Statements.ThinStore

/-! The active coordinates are uniquely determined by the space.
They can only disappear on passing to a smaller space. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d : ℕ} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}

namespace Outer

noncomputable def activeSet (H : Space d) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun i => ∃ x ∈ H, x i ≠ 0

theorem mem_active : i ∈ activeSet H ↔ ∃ x ∈ H, x i ≠ 0 := by
  classical
  simp [activeSet]

theorem unit_value (i : Fin d) (x : Stock d) : evaluate (Eliminate.unit i) x = x i := by
  simp [evaluate,Eliminate.unit,ite_mul]

theorem active_supported (H : Space d) : Supported (activeSet H) H := by
  intro x hx i hi
  by_contra h
  exact hi (mem_active.mpr ⟨x,hx,h⟩)

theorem active_responsive (H : Space d) : Responsive (activeSet H) H := by
  intro i hi
  obtain ⟨x,hx,he⟩ := mem_active.mp hi
  exact ⟨x,hx,by rwa [unit_value]⟩

theorem active_mono (h : K ≤ H) : activeSet K ⊆ activeSet H := by
  intro i hi
  obtain ⟨x,hx,he⟩ := mem_active.mp hi
  exact mem_active.mpr ⟨x,h hx,he⟩

theorem active_unique (hs : Supported J H) (hr : Responsive J H) : J = activeSet H := by
  ext i
  constructor
  · intro hi
    obtain ⟨x,hx,he⟩ := hr i hi
    rw [unit_value] at he
    exact mem_active.mpr ⟨x,hx,he⟩
  · intro hi
    obtain ⟨x,hx,he⟩ := mem_active.mp hi
    by_contra hn
    exact he (hs x hx i hn)

end Outer

theorem active_set (H : Space d) : ∃! J : Finset (Fin d), Supported J H ∧ Responsive J H :=
  ⟨Outer.activeSet H,⟨Outer.active_supported H,Outer.active_responsive H⟩,
    fun _ h => Outer.active_unique h.1 h.2⟩

end VASS.Ordinary.Raw.Terminal
