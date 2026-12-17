import Proofs.Upper.RecursiveCosts.Step

/-! The test count uses only D. All other charges can use
the larger size L and the height selected in this window. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {D : ℕ} {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}
variable {t₁ s₀ s₁ u₀ : ℕ} {G' K' : List (Arc d)} {A' : Chunk d}
variable {w₀ : ℕ} {Γ' : Finset (Letter d P)}
variable {B₀ Y₀ : ℕ}

theorem recursive_costs : RecursiveCosts := by
  refine ⟨room_next,tests_next,?_,?_⟩
  · intro g b
    let I := {p : ℕ × ℕ × ℕ // p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2}
    let X (p : I) := p.val.2.2
    have h := RR.start X
    have hd : Within (RR.family X) (fun p => p.val.1) := h.lower fun p => p.property.1
    have hp : Within (RR.family X) (fun p => p.val.2.1) := h.lower fun p => p.property.2
    have hc : Within (RR.family X) (fun p => Fintype.card (Letter p.val.1 p.val.2.1)) :=
      (Letter.bound hd hp).lower (fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..))
    have hbase := ((((Within.const 2).mul hd).add (.const 4)).add
      ((hc.add (RR.nested h g)).add (.const 1))).add (RR.nested h b)
    have hexp := ((Within.const 4).mul (hc.add (.const 1))).pow hd
    obtain ⟨t,ht⟩ := hbase.pow hexp
    exact ⟨t,fun d P D hd hp => ht ⟨(d,P,D),hd,hp⟩⟩
  intro g f
  let I := {p : ℕ × ℕ × ℕ × ℕ // p.1 ≤ p.2.2.1 ∧ p.2.1 ≤ p.2.2.1}
  let X (p : I) := p.val.2.2.1 + p.val.2.2.2
  have h := RR.start X
  have hl : Within (RR.family X) (fun p => p.val.2.2.1) := h.lower fun _ => Nat.le_add_right ..
  have hb : Within (RR.family X) (fun p => p.val.2.2.2) := h.lower fun _ => Nat.le_add_left ..
  have hd : Within (RR.family X) (fun p => p.val.1) := hl.lower fun p => p.property.1
  have hD : Within (RR.family X) (fun p => p.val.2.1) := hl.lower fun p => p.property.2
  have hY := ((hl.add (RR.nested hD g)).add (.const 10)).pow ((Within.const 16).pow hd)
  obtain ⟨t,ht⟩ := (hY.pow ((Within.const 2).mul hd)).mul (RR.nested (hY.add hb) f)
  exact ⟨t,fun d D L B hd hD => ht ⟨(d,D,L,B),hd,hD⟩⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
