import Statements.OuterPorts
import Proofs.Upper.Potential.Theorem

/-! An integer potential obtained from the original traversal
gives the relative change on every later run. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping

variable {d L M E p q : ℕ} {F : Journey d} {G w : List (Arc d)} {x y : Config d}
  {H : Space d} {J : Finset (Fin d)} {c : ℕ → Row d} {a b : Stocking d}

theorem offsets_change {z : Config d} (hc : Offsets G z c M) (he : cycleSpace G ≤ H)
    (hw : Run G x w y) : signedChange c x.pc y.pc x.stock y.stock ∈ H := by
  have hr : Journey.Levels G H (fun p => liftRow (c p)) M :=
    ⟨fun p i => lift_bound (hc.norm p i),fun e h => he (hc.edges e h)⟩
  rw [signedChange,Journey.run_change hw]
  have hy := hr.walk hw.walk
  unfold Journey.Transmit at hy
  convert hy using 1
  abel

theorem fixed_change (hs : Supported J H) (h : signedChange c p q a b ∈ H) :
    ∀ i ∉ J, (b i : ℤ) - a i = c q i - c p i := by
  intro i hi
  have hz : (b i : ℝ) - a i - ((c q i : ℝ) - c p i) = 0 := hs _ h i hi
  exact_mod_cast sub_eq_zero.mp hz

theorem same_floor (h : ∀ i ∉ J, (b i : ℤ) - a i = c q i - c p i) :
    Spine.Floor J c p a ↔ Spine.Floor J c q b := by
  constructor
  · intro hf z i hi
    have h₁ := hf z i hi
    have h₂ := h i hi
    omega
  · intro hf z i hi
    have h₁ := hf z i hi
    have h₂ := h i hi
    omega

theorem same_level (h : signedChange c p q a b ∈ H) (v : Stock d) :
    liftMark a - v ∈ H ↔ liftMark b - shift c p q v ∈ H := by
  unfold signedChange at h
  unfold shift
  constructor
  · intro hv
    convert H.add_mem h hv using 1
    abel
  · intro hv
    convert H.sub_mem hv h using 1
    abel

end VASS.Ordinary.Raw.Terminal.Outer
