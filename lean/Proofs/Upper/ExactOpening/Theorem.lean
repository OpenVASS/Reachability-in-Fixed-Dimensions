import Proofs.Upper.ExactOpening.Fragment

/-! Transfer the floor to an actual representative of the opening,
omit tests with a strict rank decrease, then return to the nominal
opening on all tested coordinates. -/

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

theorem exact_opening : ExactOpening := by
  intro e w
  obtain ⟨j,hj⟩ := rank_omit
  obtain ⟨u,_,hu⟩ := Piece.floor_cost 0 w j 0
  refine ⟨u+e+1,?_⟩
  intro d L a b c r X h G A H T x m α hr ih sc V hs ht hd hb ho hp hx hα hf hv hX
  obtain ⟨y,hy,he⟩ := hx
  have hp' : Ledger.Paid T y m := hp.mono (fun _ hi => (he _ hi).le)
  have hf' : Ledger.Floor T y m α := by
    intro p h
    exact (hf _ h).trans (mass_le (fun i hi => by simp [he i hi]))
  have hm : ∀ z ∈ m, z ∈ V := silent_offers sc.space ho
  have hn : ∃ n ≤ Piece.drops j d L (price w L), RankEases V T y m n := by
    obtain ⟨H₀,W,h₀,h₁⟩ := hs
    rw [h₁] at hm hy ht ⊢
    exact hj H₀ W T y m α _ h₀ ht hy hm hα hp' hf' hv
  obtain ⟨n,hn,hease⟩ := hn
  have h₁ : n ≤ price (u+e) L :=
    (hn.trans (hu d L sc.dim).1).trans (price.mono (Nat.le_add_right ..) le_rfl)
  have h₂ : price e L ≤ price (u+e) L := price.mono (Nat.le_add_left ..) le_rfl
  have hs' := exact_omissions (h := h) hr ih sc hs hd hease hb ho hp'
  exact ((hs'.recover (T := T) (x := x) (fun i hi => (he i hi).symm)
    (by simp [FreeOrder])).relax le_rfl ((price.mul h₁ h₂).trans hX)
      (h₂.trans ((price.mono (Nat.le_succ _) le_rfl).trans hX)) le_rfl)

end VASS.Ordinary.Raw.Terminal.Redemption
