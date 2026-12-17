import Statements.FreshSigns

/-! The starting rank sum in HD §4 and its rank-one sign
consequence for any subset of the original tests. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L s h U M B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F : Journey d} {H K : Space d} {J V W : Finset (Fin d)} {i : Fin d}
  {A : Middle d} {C : Chunk d} {t : List (Chunk d)}

noncomputable section

def mask (W : Finset (Fin d)) : Stock d →ₗ[ℝ] Stock d where
  toFun := fun x i => if i ∈ W then x i else 0
  map_add' := by
    intro x y;funext i
    by_cases h : i ∈ W <;> simp [h]
  map_smul' := by
    intro c x;funext i
    by_cases h : i ∈ W <;> simp [h]

def rankOn (H : Space d) (W : Finset (Fin d)) := dimension (H.map (mask W))

def PositiveLine (H : Space d) (D : Finset (Fin d)) :=
  ∃ j ∈ D, ∃ a : Stock d, a j = 1 ∧ (∀ i ∈ D, 0 < a i) ∧
    ∀ v ∈ H, ∀ i ∈ D, v i = v j * a i

def ProjectionRanks : Prop :=
  (∀ {d : ℕ} (H : Space d) (W : Finset (Fin d)),
    rankOn H W + dimension (silentSpace H W) = dimension H) ∧
  (∀ {d : ℕ} (H : Space d) (J W : Finset (Fin d)), Supported J H →
    let K := silentSpace H W
    rankOn K (J \ W) = dimension K ∧
    ∀ x ∈ K, ∀ y ∈ K, (∀ i ∈ J \ W, x i = y i) → x = y) ∧
  (∀ {d : ℕ} (H : Space d) (J : Finset (Fin d)) (B : ℕ) (t : List (Chunk d)),
    Directions H J B t → ∀ C ∈ t, ∀ D ⊆ J \ C.waiting,
    let K := silentSpace H C.waiting
    (∃ a ∈ K, Available D a) ∧ (rankOn K D = 1 → PositiveLine K D))

end
end VASS.Ordinary.Raw.Terminal
