import Statements.LocalInheritance
import Proofs.Upper.LocalGraphs.Theorem
import Proofs.Upper.DetectingWord.Theorem

/-! Preserve the entering graph bounds along the long branch.
The short branch uses the visit count alone. -/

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

open Reservation (short_word)

theorem pooled_choice (e f g : ℕ) :
    ∃ w, ∀ {d L P n a b k c r : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
      3 ≤ r → Reservation.Inherited e c (r-1) → WordAt r c f g → Scene G A H L →
      let V := silentSpace H A.waiting
      SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*r →
      P ≤ L → n ≤ L+1 → ((∃ D, Entry G A H Z P D L a b ∧ price g D ≤ k) ∨ n ≤ k) →
      Pooled G A a b P n → OfferedList G A a b m → Ledger.Paid T x m →
      Z.Ready G A V T x a b m L → Monotone R →
      Z.Choice G A V T x a b m c (r-1) (fun B => price w (L+B)) R k 1 := by
  obtain ⟨u,hu⟩ := short_word e
  refine ⟨u+f,?_⟩
  intro d L P n a b k c r G A H Z T x m R hr ih hw sc V hs hd hP hn hk hpo ho hp hz hR
  have hab : a ≤ b := by cases ho with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  obtain ⟨cs,hcs,hn',hp'⟩ := hpo
  obtain ⟨ds,hds,hpool,he,hsub⟩ := hp'.slice hcs le_rfl hab (Nat.lt_succ_self _) ho
  have nd : ds.length ≤ n :=
    (show ds.length ≤ cs.length by simpa only [List.length_map] using hsub.length_le).trans hn'
  rw [← he] at hp hz ⊢
  rcases hk with h|h
  · obtain ⟨D,hD,h⟩ := h
    exact (hw G A H Z T x ds R sc hD hd hab hds hpool (nd.trans hn) hp hz hR).relax
      h (fun _ => price.mono (Nat.le_add_left ..) le_rfl)
      (fun _ => Nat.mul_le_mul_left _ (price.mono (Nat.le_add_left ..) le_rfl))
  exact (hu G A H Z T x ds R hr ih sc hs hd hP hab hds (nd.trans hn) hp hz hR).relax
    (nd.trans h) (fun _ => price.mono (Nat.le_add_right ..) le_rfl)
    (fun _ => Nat.mul_le_mul_left _ (price.mono (Nat.le_add_right ..) le_rfl))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
