import Statements.DonorPrefix
import Proofs.Upper.SuffixPlan.Theorem

/-! An earlier fragment uses one unit of the donor. The marks
are fixed at the original stock, before any omissions. -/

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

theorem advance (sc : Scene G A H L) (ho : OfferedList G A a b m)
    (hx : x-y ∈ silentSpace H A.waiting) :
    x+m.sum-y ∈ silentSpace H A.waiting := by
  rw [add_sub_right_comm]
  exact Submodule.add_mem _ hx (sum_mem_space (silent_offers sc.space ho))

theorem ready (hf : F.Valid G A) (he : E.Valid G A)
    (hm : mark V y E = mark V y F) (ht : R ⊆ T) (hr : rankOn V R = rankOn V T)
    (hx : x-y ∈ V) (hp : Budget F.letter F.moves m)
    (ha : F.first ≤ a) (hb : b ≤ F.last) (hP : P ≤ L) (hN : N ≤ L) :
    ((deposit T E).part (units N 1)).Ready G A V R x a b m L := by
  have hh : E.letter = F.letter := congrArg Prod.fst hm
  have hu : 0 < units N 1 := by unfold Reservation.units; positivity
  have h₁ : 1 ≤ (L+1 : ℝ)*units N 1 := by
    apply (units_bound (L := N) (n := 1) le_rfl).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hN) hu.le
  constructor
  · simpa only [Reservation.Sized,deposit,Reservation.part,mul_one] using
      And.intro (hP.trans (Nat.le_succ _)) (And.intro h₁ h₁)
  · intro l hl hr v hv
    change E.letter.admits v
    rw [hh]
    exact hf.include_moves l (ha.trans hl) (hr.trans hb) v hv
  · change E.letter.admits (scaled (units N 1) E.moves).sum
    rw [sum_scaled]
    exact he.admits.scale hu.le
  · have h := donor (F := fees) (sound_fees F.letter) hm ht hr hp
      (show Represents V R (x-y) from ⟨_,hx,fun _ _ => rfl⟩) hu (units_le (by omega))
    simpa only [Reservation.part,deposit,mul_one,allowance_scaled hu.le,hh] using h

theorem fragment (ih : Joint e c j) (sc : Scene G A H L)
    (hV : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*j+1)
    (hx : x-y ∈ silentSpace H A.waiting)
    (hf : F.Valid G A) (hv : Visits G A i l ds) (he : E ∈ ds)
    (hm : mark (silentSpace H A.waiting) y E = mark (silentSpace H A.waiting) y F)
    (ha : F.first ≤ a) (hb : b ≤ F.last) (ho : OfferedList G A a b m)
    (hp : Budget F.letter F.moves m) (ht : R ⊆ T)
    (hfree : FreeOrder (T \ R) x m) (hpaid : Ledger.Paid R x m)
    (hP : P ≤ L) (hN : N ≤ L) (hX : selectionCost e 3 1 L ≤ X) :
    PlanFor G A T x a b m ds (units N 1) c j X X h := by
  have hl := hb.trans hf.end_le
  rcases (rankOn_mono (silentSpace H A.waiting) ht).eq_or_lt with hr|hr
  · have hz := ready hf (hv.mem he).2.2 hm ht hr hx hp ha hb hP hN
    exact PlanFor.reserved (ih.2 G A H _ R x m sc hV (by omega) hl ho hpaid hz hX)
      hv he (units_nonneg ..) ht hr hfree
  · have hr' : Base j (rankOn H A.waiting) (silentSpace H A.waiting) R := by
      unfold Base
      omega
    exact PlanFor.ordinary ((ih.1 G A H R x m sc hr' hl ho hpaid hX).restore hfree)
      hv (units_nonneg ..)

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
