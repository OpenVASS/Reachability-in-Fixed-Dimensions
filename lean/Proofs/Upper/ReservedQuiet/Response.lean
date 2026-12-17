import Statements.ReservedQuiet
import Proofs.Upper.LetterMeet.Theorem
import Proofs.Upper.GuardedVisits.Theorem
import Proofs.Upper.StockCredit.Visit
import Proofs.Upper.PaidSections.Silent

/-! Each response can use a fraction proportional to its original
visit count. A change of the nominal list keeps the same permission
when the total is preserved and variations do not increase. -/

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
variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

namespace Reservation

open Alphabet

theorem Ready.reduce (hz : Z.Ready G A V T x a b p L) (hi : a ≤ i) (hl : l ≤ b)
    (hy : y-x ∈ V) (hb : Budget Z.cone p q) :
    Z.Ready G A V T y i l q L := by
  simpa using hz.portion (Finset.Subset.refl T) rfl hi hl hy hb zero_lt_one le_rfl
    (k := 1) (by simp) (M := L) (by simp)

theorem Ready.cut (hz : Z.Ready G A V T x a b p L) (hi : a ≤ i) (hl : l ≤ b) :
    Z.Ready G A V T x i l p L :=
  ⟨hz.size,hz.cover.sub hi hl,hz.funds,hz.grant⟩

theorem Ready.direct (hz : Z.Ready G A V T x a b p L) (hα : 0 ≤ α)
    (hp : Preserves p t) : (Z.part α).Settles V T p t := by
  refine ⟨[],[],[],[],⟨hz.grant.subset,.nil,.nil,by simpa using hp⟩,?_,by simp,?_⟩
  · apply unused_budget
    change Z.cone.admits (scaled α Z.deposit).sum
    rw [sum_scaled]
    exact hz.funds.scale hα
  simpa [part] using mul_nonneg (mul_nonneg hα hz.grant.fraction.1.le) hz.grant.credit

theorem Ready.quick (hz : Z.Ready G A V T x a b p L) (hα : 0 ≤ α)
    (hs : Service G A T x a b M h (n*M) p) :
    (Z.part α).Plan G A V T x a b p c j (n*M) M h := by
  apply NestedWindows.fixed service_stable
  obtain ⟨t,ht,hn,he,hp⟩ := hs
  refine ⟨t,ht,hn.trans ?_,hz.direct hα he,hp⟩
  by_cases hm : M = 0
  · simp [hm]
  exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero hm) _)

def Response (Z : Reservation d) (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (T : Finset (Fin d)) (L c j : ℕ) (x : Stock d) (a b n M h : ℕ) (m : List (Stock d)) :=
  n ≤ L+1 → (∀ v ∈ m, v ∈ V ∧ Z.cone.admits v) →
  ∀ i l, i ≤ a → b ≤ l+1 → i ≤ l → Z.Ready G A V T x i l m L →
    (Z.part (units L n)).Plan G A V T x i l m c j (n*M) M h

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
