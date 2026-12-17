import Proofs.Upper.ReservedTests.Units

/-! A single visit is either pooled at its last cut or sent
to the inherited call on a store. Each branch leaves the same
number of outer tests to the rest of the word. -/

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

structure Test (d L P e : ℕ) (μ : ℕ → ℕ) : Prop where
  increasing : Monotone μ
  cap : ∀ B, P + visitCap d P P ≤ μ B
  positive : ∀ B, 1 ≤ μ B
  failed : ∀ B, let U := (L+1)*(L+1)
                price e (U+U*Store.width B) ≤ μ B

theorem test_size (e : ℕ) :
    ∃ f, 1 ≤ f ∧ ∀ d L P, d ≤ L → P ≤ L → Test d L P e (fun B => price f (L+B)) := by
  obtain ⟨u,hu⟩ := failure_size e
  obtain ⟨v,hv⟩ := visit_cones
  let f := (3+u+1)+(v+1)
  refine ⟨f,by unfold f;omega,?_⟩
  intro d L P hd hP
  refine ⟨fun _ _ he => price.mono le_rfl (Nat.add_le_add_left he _),?_,?_,?_⟩
  · intro B
    have h₁ := (hv d P).2.1
    have h₂ : P + visitCap d P P ≤ elementary v (d+P) :=
      (Nat.add_le_add_right (Nat.le_add_left ..) _).trans h₁
    have h₃ : d+P ≤ L+B+(L+B) := by omega
    exact h₂.trans ((elementary_mono _ h₃).trans
      ((selectionCost.pad (by decide : 2 ≤ 3) (le_refl 1) (le_refl v)).trans
        ((selectionCost.doubled (by decide) le_rfl).trans
          (price.mono (by unfold f;omega) le_rfl))))
  · exact fun B => (show 1 ≤ L+B+f by unfold f;omega).trans (selectionCost.ge ..)
  intro B U
  have h : L+1 ≤ price 1 (L+B) := (by omega : L+1 ≤ L+B+1).trans (selectionCost.ge ..)
  have hB : B ≤ price 2 (L+B) := (Nat.le_add_left ..).trans (price.base ..)
  exact (hu U B).trans (price.nested (by unfold f;omega) (price.add (price.mul h h) hB))

theorem one_visit (hr : 3 ≤ r) (ih : Inherited e c (r-1)) (sc : Scene G A H L)
    (hs : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (ht : Test d L P e μ) (hf : F.Valid G A) (hp : Ledger.Paid T x F.moves)
    (hz : Z.Ready G A (silentSpace H A.waiting) T x F.first F.last F.moves L) :
    (Z.part (units L 1)).Choice G A (silentSpace H A.waiting) T x F.first F.last F.moves
      c (r-1) μ R₀ 1 1 := by
  intro s t z hw
  have hz' := hz.units (le_refl 1) (Nat.succ_pos L)
  obtain ⟨i,hi,hlen⟩ := Piece.bisect (le_refl (0+1)) hw
  by_cases hit : AllRaised G A (R₀ i) F.last
  · have hv : Visits G A F.first (F.last+1) [F] := .cons hf (.nil _)
    have hp' : Ledger.Paid T x (moves [F]) := by simpa using hp
    have hc := Alphabet.Cover.pooled hv hit hv.coarsens.2 (paid_coarsen hv.coarsens.1 hp')
      (ht.cap (R₀ s)) (ht.positive _) hv.coarsens.1.preserves
    have h := hc F.first F.last le_rfl le_rfl hf.order
    simp only [moves_cons,moves_nil,List.append_nil,List.length_singleton,one_mul] at h
    refine ⟨s,i,hi,?_⟩
    rw [one_mul]
    exact hz'.ordinary (RankSelection.Plan.single h (by omega) (ht.positive _))
  rw [Nat.zero_add] at hlen
  refine ⟨i,t,⟨(Nat.le_add_right ..).trans hi.2.2,le_rfl,hlen⟩,?_⟩
  rw [one_mul]
  exact failed_plan hr ih (scene_mono sc (square_le L)) (hs.mono (square_le L))
    hd hf.end_le hit hf.source hp hz' (ht.failed _)

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
