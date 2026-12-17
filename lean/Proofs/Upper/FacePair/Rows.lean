import Statements.FacePair
import Proofs.Upper.SignedRays.Theorem
import Proofs.Upper.PointRetention.Theorem

/-! The alphabet intersection already pays for all the outside
rows. Nonnegativity on the smaller cone permits re-encoding each
outside row, with its original coefficients. -/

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

theorem common_rows : CommonRows := by
  intro d P B I J hc hb j
  rcases j with j|j|j
  · have he : ∀ x, I.generates x → 0 ≤ evaluate (Retain.row J j) x :=
      fun x hx => row_nonneg (hc _ (.single hx)) j
    obtain ⟨i,hi⟩ := row_of_valid (fun l => (row_bounded J j l).trans hb) he
    refine ⟨.inl i,?_⟩
    apply LinearMap.ext
    intro v
    simp only [fees_apply,Sum.elim_inl,hi]
  · exact ⟨.inr (.inl j),rfl⟩
  exact ⟨.inr (.inr j),rfl⟩

theorem price_large (d n M : ℕ) (hn : 0 < n) : M ≤ priceBound d n M := by
  unfold priceBound Linear.box
  have h₁ : M ≤ (2*d+n+1)*M := Nat.le_mul_of_pos_left _ (by omega)
  exact (show M ≤ 2*((2*d+n+1)*M)+1 by omega).trans (Nat.le_self_pow hn.ne' _)

theorem rows_large (d P : ℕ) : columnBound d P ≤ rowBound d P :=
  (Nat.le_succ _).trans (price_large _ _ _ (by positivity))

theorem meet_rows (d P B : ℕ) : rowBound d B ≤ rowBound d (meetWidth d P B) := by
  have hb : rowBound d B ≤ meetHeight d P B :=
    (Nat.le_add_left ..).trans (Nat.le_succ _)
  have hn : 0 < Fintype.card (PriceCode d P ⊕ PriceCode d B) := by
    simp only [PriceCode,Fintype.card_sum,Fintype.card_fun,Fintype.card_fin]
    positivity
  have h := hb.trans (price_large d _ _ hn)
  have hh : rowBound d B ≤ meetWidth d P B := h.trans (Nat.le_add_left ..)
  exact hh.trans ((column_large ..).trans (rows_large ..))

theorem outside_face (hc : ∀ x, I.admits x → J.admits x) (hb : rowBound d B ≤ rowBound d P)
    (hm : Budget J m p) (hf : Face V (fees I) (allowance p) α v₀) :
    Face V (fees J) (allowance m) α v₀ := by
  have h := common_rows I J hc hb
  refine ⟨hf.1,?_,?_⟩
  · intro j
    obtain ⟨i,hi⟩ := h j
    rw [← hi]
    exact hf.2.1 i
  intro j hj
  obtain ⟨i,hi⟩ := h j
  rw [← hi]
  apply hf.2.2 i
  rw [hi]
  exact ((fees_below.mpr hm) j).trans_lt hj

theorem allowance_single (x : Stock d) : allowance [x] = (x,variation x) := by
  simp [allowance,expense_cons]

theorem allowance_pair (he : variation (x+y) = variation x + variation y) :
    allowance [x+y] = allowance [x] + allowance [y] := by
  rw [allowance_single,allowance_single,allowance_single,he]
  rfl

theorem fees_nonneg (h : I.admits p.sum) (i) : 0 ≤ fees I i (allowance p) :=
  (fees_iff ..).mpr ⟨h,abs_sum p⟩ i

end VASS.Ordinary.Raw.Terminal.Redemption
