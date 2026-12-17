import Statements.OrdinarySplit
import Proofs.Upper.DonorPrefix.Theorem

/-! The number of bisections depends on the alphabet alone.
The number of fragments enters only in the local price. -/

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
variable {w₀ : ℕ}

theorem mark_bound {I : Type} {F : Bounds.Family I} {D P : I → ℕ}
    (hd : Bounds.Within F D) (hp : Bounds.Within F P) :
    Bounds.Within F (fun i => Fintype.card (Mark (D i) (P i))) := by
  have h₁ : Bounds.Within F (fun i => Fintype.card (Letter (D i) (P i))) :=
    (Letter.bound hd hp).lower (fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have h₂ : Bounds.Within F (fun i => Fintype.card (Fee (D i) (P i))) :=
    (budget_bound hd hp).lower (fun _ => Nat.le_add_right ..)
  simp only [Mark,refined_card]
  exact h₁.mul ((Bounds.Within.const 2).pow (((Bounds.Within.const 2).pow hd).mul h₂))

theorem marks : ∃ g, ∀ d P, Fintype.card (Mark d P) ≤ elementary g (d+P) := by
  let x (p : ℕ × ℕ) := p.1 + p.2
  have hx := elementary_start x
  have hd : Bounds.Within (elementaryFamily x) Prod.fst := hx.lower fun _ => Nat.le_add_right ..
  have hp : Bounds.Within (elementaryFamily x) Prod.snd := hx.lower fun _ => Nat.le_add_left ..
  obtain ⟨g,hg⟩ := mark_bound hd hp
  exact ⟨g,fun d P => hg (d,P)⟩

def pieces (L w : ℕ) := (L+1)*(2*L*price w L+1)

theorem pieces_price (w L B : ℕ) : pieces L w + (L+1) ≤ price (w+7) (L+B) := by
  have h : L+1 ≤ price (w+2) (L+B) :=
    (show L+1 ≤ L+B+(w+2) by omega).trans (selectionCost.ge ..)
  have h₀ : 2 ≤ price (w+2) (L+B) :=
    (show 2 ≤ L+B+(w+2) by omega).trans (selectionCost.ge ..)
  have h₁ := price.mul h₀ ((Nat.le_succ _).trans h)
  have h₂ := price.mul h₁ (price.mono (by omega : w ≤ w+3) (Nat.le_add_right L B))
  have h₃ := price.add h₂ ((show 1 ≤ L+1 by omega).trans (h.trans (price.mono (by omega : w+2 ≤ w+4) le_rfl)))
  have h₄ := price.mul (h.trans (price.mono (by omega : w+2 ≤ w+5) le_rfl)) h₃
  exact price.add h₄ (h.trans (price.mono (by omega : w+2 ≤ w+6) le_rfl))

theorem pieces_bound (hd : d ≤ L) (hl : n ≤ L+1) :
    n * (2*T.card*price w₀ L+1) ≤ pieces L w₀ := by
  have ht : T.card ≤ L := (T.card_le_univ.trans (Fintype.card_fin _).le).trans hd
  exact Nat.mul_le_mul hl (Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)))

structure Rates (d L P e N : ℕ) (μ : ℕ → ℕ) : Prop where
  increasing : Monotone μ
  cap : ∀ B, P + visitCap d P P ≤ μ B
  positive : ∀ B, 1 ≤ μ B
  failure : ∀ B, price e (L+L*Store.width B) ≤ μ B
  success : ∀ B, price e (L+N) ≤ μ B

theorem rates (e w : ℕ) :
    ∃ f, ∀ d L P, d ≤ L → P ≤ L →
      Rates d L P e (pieces L w) (fun B => price f (L+B)) := by
  obtain ⟨u,_,hu⟩ := Reservation.test_size e
  let f := u+w+7+e+1
  refine ⟨f,?_⟩
  intro d L P hd hP
  have ht := hu d L P hd hP
  have hh (B) : price u (L+B) ≤ price f (L+B) := price.mono (by unfold f;omega) le_rfl
  refine ⟨fun _ _ he => price.mono le_rfl (Nat.add_le_add_left he _),
    fun B => (ht.cap B).trans (hh _),fun B => (ht.positive B).trans (hh _),?_,?_⟩
  · intro B
    have hL := Reservation.square_le L
    exact (price.mono le_rfl (Nat.add_le_add hL (Nat.mul_le_mul_right _ hL))).trans
      ((ht.failed _).trans (hh _))
  · intro B
    exact price.nested (by unfold f;omega : w+7+e+1 ≤ f)
      ((show L+pieces L w ≤ pieces L w + (L+1) by omega).trans (pieces_price w L B))

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
