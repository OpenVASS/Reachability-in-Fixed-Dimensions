import Proofs.Upper.ReservedWord.Plan

/-! The first reservation costs one unit in the alphabet bound.
Use the actual silent space in the reserved selection. Its stock
rank cannot exceed the dimension at the critical call. -/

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

theorem first_size (f g : ℕ) : ∃ u v, (∀ L t, price f (L+L*L+t) ≤ price u (L+t)) ∧
    ∀ n, elementary g (n+1) ≤ elementary v n := by
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨v,hv⟩ := (h.add (.const 1)).elementary g
  obtain ⟨a,ha⟩ := (h.add (h.mul h)).add h
  refine ⟨a+f+1,v,?_,hv⟩
  intro L t
  apply price.nested (c := a) le_rfl
  have hl : L ≤ L+t := Nat.le_add_right ..
  exact (Nat.add_le_add (Nat.add_le_add hl (Nat.mul_le_mul hl hl)) (Nat.le_add_left ..)).trans
    ((ha _).trans (price.pad le_rfl le_rfl))

theorem long_of_reserved (h : ReservedWord) : LongWord := by
  obtain ⟨c,f,g,hw⟩ := h
  obtain ⟨u,v,hu,hv⟩ := first_size f g
  refine ⟨c,u,v,?_⟩
  intro r hr d L a b P G A H T x cs μ sc hd hP hab hcs hpool hn hp hμ p q z hl
  obtain ⟨hs,hd,_⟩ := hd
  obtain ⟨V,hV,sc',he,hsm⟩ := smaller_scene sc
  let B := Reservation.openPool T (moves cs)
  have ht : Supported T (silentSpace V A.waiting) :=
    fun v h => hs v ⟨hV h.1,h.2⟩
  have h₁ : rankOn V A.waiting + rankOn (silentSpace V A.waiting) T ≤ 2*r := by
    rw [rank_supported ht,he,←hd]
    exact Nat.add_le_add_left (dim_le (show silentSpace V A.waiting ≤ silentSpace H A.waiting
      from fun _ h => ⟨hV h.1,h.2⟩)) _
  have h₂ : L ≤ L+L*L := Nat.le_add_right ..
  have h₃ : elementary g (d+P+B.width) ≤ elementary v (d+P) := hv _
  obtain ⟨i,l,h₄,ans⟩ := hw r hr G A V B T x cs μ sc' hsm h₁ (hP.trans h₂)
    hab hcs hpool (hn.trans (Nat.succ_le_succ h₂)) hp (Reservation.start ..) hμ p q z
    ((Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right h₃ z)) _).trans hl)
  exact ⟨i,l,h₄,(ans.cancel ht).relax le_rfl (hu _ _) (hu _ _) le_rfl⟩

end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary

theorem even_from_reserved : EvenFromReserved := fun h =>
  even_from_long (Raw.Terminal.Redemption.long_of_reserved h)

end VASS.Ordinary
