import Statements.ReservedInheritance
import Proofs.Upper.ReservedTests.Theorem

/-! Slicing a pooled interval of the stored graph preserves its
alphabet and cannot increase the number of visits. Either estimate
therefore gives a test count for the requested movement list. -/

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

theorem pooled_choice (e f g : ℕ) :
    ∃ w, ∀ {d L P n a b k c r : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
      3 ≤ r → Inherited e c (r-1) → LongAt r c f g → Scene G A H L →
      let V := silentSpace H A.waiting
      SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*r →
      P ≤ L → n ≤ L+1 → (elementary g (d+P+Z.width) ≤ k ∨ n ≤ k) →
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
  · intro p q z hlen
    obtain ⟨i,l,h₁,h₂⟩ := hw G A H Z T x ds R sc hs hd hP hab hds hpool
      (nd.trans hn) hp hz hR p q z
        ((Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right h _)) _).trans hlen)
    refine ⟨i,l,h₁,?_⟩
    rw [one_mul]
    exact h₂.relax le_rfl (price.mono (Nat.le_add_left ..) le_rfl)
      (price.mono (Nat.le_add_left ..) le_rfl) le_rfl
  exact (hu G A H Z T x ds R hr ih sc hs hd hP hab hds (nd.trans hn) hp hz hR).relax
    (nd.trans h) (fun _ => price.mono (Nat.le_add_right ..) le_rfl)
    (fun _ => Nat.mul_le_mul_left _ (price.mono (Nat.le_add_right ..) le_rfl))

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
