import Proofs.Upper.LetterMeet.Linear

/-! Use both sets of WA inequalities at once. Neither the number
of rows nor the determinant bound sees the stored run. -/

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
variable {J : Letter d B} {J' : Letter d M} {es : List (Visit d M)}

def meetHeight (d P B : ℕ) := rowBound d P + rowBound d B + 1

def meetWidth (d P B : ℕ) :=
  P + visitCap d P P +
    priceBound d (Fintype.card (PriceCode d P ⊕ PriceCode d B)) (meetHeight d P B)

theorem meet_bound : ∃ c, ∀ d P B, meetWidth d P B ≤ elementary c (d+P+B) := by
  let x (p : ℕ × ℕ × ℕ) := p.1+p.2.1+p.2.2
  have h := elementary_start x
  have hd : Bounds.Within (elementaryFamily x) Prod.fst :=
    h.lower fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hp : Bounds.Within (elementaryFamily x) (fun p => p.2.1) :=
    h.lower fun _ => (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hb : Bounds.Within (elementaryFamily x) (fun p => p.2.2) :=
    h.lower fun _ => Nat.le_add_left ..
  have h₁ := (budget_bound hd hp).add (budget_bound hd hb)
  have h₂ : Bounds.Within (elementaryFamily x) (fun p =>
      Fintype.card (PriceCode p.1 p.2.1 ⊕ PriceCode p.1 p.2.2)) := by
    apply h₁.lower
    intro p
    simp only [Fee,Fintype.card_sum]
    omega
  have h₃ : Bounds.Within (elementaryFamily x) (fun p => meetHeight p.1 p.2.1 p.2.2) := by
    apply (h₁.add (.const 1)).lower
    intro p
    unfold meetHeight
    omega
  have h₄ := Framed.box_bound (((Bounds.Within.const 2).mul hd).add h₂) h₂ h₃
  obtain ⟨c,hc⟩ := (Letter.bound hd hp).add h₄
  refine ⟨c,fun d P B => le_trans ?_ (hc (d,P,B))⟩
  apply Nat.add_le_add _ le_rfl
  exact Nat.add_le_add_right (Nat.le_add_left ..) _

theorem meet_letters (I : Letter d P) (J : Letter d B) :
    ∃ K : Letter d (meetWidth d P B), ∀ x, K.admits x ↔ I.admits x ∧ J.admits x := by
  let U := Sum.elim (Retain.row I) (Retain.row J)
  have hf : Fits (meetHeight d P B) U := by
    rintro (i|j) l
    · exact (row_bounded I i l).trans ((Nat.le_add_right ..).trans (Nat.le_succ _))
    exact (row_bounded J j l).trans ((Nat.le_add_left ..).trans (Nat.le_succ _))
  obtain ⟨K,hK⟩ := linear_letter (M := meetWidth d P B) U (Nat.succ_pos _) hf
    (Nat.le_add_left ..)
  refine ⟨K,fun x => (hK x).trans ⟨?_,?_⟩⟩
  · intro hx
    exact ⟨row_test (fun i => hx (.inl i)),row_test (fun j => hx (.inr j))⟩
  rintro ⟨h,h'⟩ (i|j)
  · exact row_nonneg h i
  exact row_nonneg h' j

theorem letter_meet : LetterMeet := by
  obtain ⟨c,hc⟩ := meet_bound
  exact ⟨c,fun d P B => ⟨_,Nat.le_add_right ..,hc d P B,meet_letters⟩⟩

end VASS.Ordinary.Raw.Terminal.Redemption
