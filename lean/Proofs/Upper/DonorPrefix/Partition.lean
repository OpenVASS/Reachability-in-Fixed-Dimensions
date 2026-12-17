import Proofs.Upper.DonorPrefix.Fragment

/-! The omission partition may cut a visit at any movement,
including between two movements offered at the same position. -/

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

namespace Plain

open Alphabet

variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}
variable {E : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d}

open Greedy
open Reservation (units units_le units_bound units_nonneg units_add scene_mono)

variable {Ω Ω' : Finset (Mark d P)}

theorem PlanFor.empty (hv : Visits G A i l ds) (ha : a ≤ b)
    (hp : Ledger.Paid T x []) (hα : 0 ≤ α) :
    PlanFor G A T x a b [] ds α c j k X h :=
  ordinary (Plan.fixed (Service.nil (N := 0) ha (fun _ hi => hp.start hi)) (Nat.zero_le _))
    hv hα

theorem fragments (ih : Joint e c j) (sc : Scene G A H L)
    (hV : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*j+1)
    (hx : x-y ∈ silentSpace H A.waiting)
    (hf : F.Valid G A) (hv : Visits G A i l ds) (he : E ∈ ds)
    (hm : mark (silentSpace H A.waiting) y E = mark (silentSpace H A.waiting) y F)
    (ha : F.first ≤ a) (hb : b ≤ F.last) (ho : OfferedList G A a b m)
    (hp : Budget F.letter F.moves m) (ht : Ledger.Paid T x m) (hes : Eases T x m n)
    (hP : P ≤ L) (hN : N ≤ L) (hX : selectionCost e 3 1 L ≤ X) :
    PlanFor G A T x a b m ds (units N n) c j (n*X) X h := by
  induction hes generalizing a with
  | nil =>
    cases ho with
    | nil hab => exact .empty hv hab ht (units_nonneg ..)
  | @cons x u v n R _ hr hfree hpay _ recu =>
    obtain ⟨z,hz,hb',hu,hw⟩ := offered_split ho
    have h₁ : Budget F.letter F.moves u := hp.trans (budget_iff.mpr (by
      rw [spent_append]
      exact le_add_of_nonneg_right (spent_nonneg (at_letter hf hw (ha.trans hz) hb))))
    have h₂ : Budget F.letter F.moves v := hp.trans (budget_iff.mpr (by
      rw [spent_append]
      exact le_add_of_nonneg_left (spent_nonneg (at_letter hf hu ha (hb'.trans hb)))))
    have h₃ := fragment (h := h) ih sc hV hd hx hf hv he hm ha (hb'.trans hb) hu
      h₁ hr.1 hfree hpay hP hN hX
    have h₄ := recu (advance sc hu hx) (ha.trans hz) hw h₂ ht.last
    rw [Nat.add_comm n 1,units_add,Nat.add_mul,one_mul]
    exact h₃.append h₄ le_rfl (units_nonneg ..) (units_nonneg ..)

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
