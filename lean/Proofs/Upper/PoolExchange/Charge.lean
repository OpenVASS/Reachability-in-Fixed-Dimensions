import Proofs.Upper.PoolExchange.Orient

/-! If the chosen scale exceeds the credit cap the outside face
forces equality on the older tests. Otherwise the physical cost
is charged as a limited transaction. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}

variable {E F' : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d} {U₀ : ℕ}

open Linear.Selection
variable {J : Letter d B} {a₀ b₀ c₀ θ γ : ℝ} {v₀ w₀ : Allowance d}

theorem Face.scale (h : Face V (fees I) v₀ α w₀) (hθ : 0 ≤ θ) :
    Face V (fees I) v₀ α (θ • w₀) := by
  refine ⟨V.smul_mem θ h.1,?_,?_⟩
  · intro i
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg hθ (h.2.1 i)
  intro i hi
  rw [map_smul,h.2.2 i hi,smul_zero]

theorem Face.add {u₀ : Allowance d} (h : Face V (fees I) v₀ α w₀)
    (h' : Face V (fees I) v₀ α u₀) :
    Face V (fees I) v₀ α (w₀+u₀) := by
  refine ⟨V.add_mem h.1 h'.1,?_,?_⟩
  · intro i
    rw [map_add]
    exact add_nonneg (h.2.1 i) (h'.2.1 i)
  intro i hi
  rw [map_add,h.2.2 i hi,h'.2.2 i hi,add_zero]

theorem Face.admits (h : Face V (fees I) v₀ α w₀) : I.admits w₀.1 :=
  ((fees_iff ..).mp h.2.1).1

theorem Face.single (h : Face V (fees I) v₀ α (allowance [x])) (hθ : 0 ≤ θ) :
    Face V (fees I) v₀ α (allowance [θ • x]) := by
  rw [show [θ • x] = scaled θ [x] from rfl,allowance_scaled hθ]
  exact h.scale hθ

theorem Face.member (h : Face V (fees I) v₀ α (allowance [x])) : x ∈ V := by
  simpa [allowance] using h.1

theorem Face.letter (h : Face V (fees I) v₀ α (allowance [x])) : I.admits x := by
  simpa [allowance] using h.admits

theorem settle_draw (hz : Share V Z.older D (fees Z.cone) x (allowance m)
      (allowance Z.deposit) Z.credit Z.share Z.limit)
    (ht : T ⊆ D) (ha : α = gap V T x)
    (hy : Face V (fees Z.cone) (allowance m) α (allowance [y]))
    (hw : Face V (fees Z.cone) (allowance m) α (allowance [z₀]))
    (he : ∀ i ∈ D, y i = z₀ i)
    (hb : Budget Z.cone Z.deposit [y])
    (hc : travel Finset.univ [y] + travel Finset.univ [z₀] ≤ Z.limit*α)
    (hp : Preserves (p++[y]) (q++[z₀])) : Z.Settles V D p q := by
  have had : ∀ z ∈ [z₀], Z.cone.admits z := by simpa using hw.letter
  rcases le_or_gt α Z.credit with h|h
  · exact ⟨[],[],[y],[z₀],⟨hz.subset,.nil,.cons ⟨hy.member,hw.member,he⟩ .nil,hp⟩,hb,had,
      hc.trans (mul_le_mul_of_nonneg_left h hz.fraction.1.le)⟩
  have h' : ∀ i ∈ Z.older, y i = z₀ i := by
    subst α
    have eq : ∀ i ∈ D, (allowance [y]).1 i = (allowance [z₀]).1 i := by
      simpa [allowance] using he
    simpa [allowance] using hz.determines T ht h _ _ hy hw eq
  refine ⟨[y],[z₀],[],[],⟨hz.subset,.cons ⟨hy.member,hw.member,h'⟩ .nil,.nil,hp⟩,hb,had,?_⟩
  simpa using mul_nonneg hz.fraction.1.le hz.credit

end VASS.Ordinary.Raw.Terminal.Redemption
