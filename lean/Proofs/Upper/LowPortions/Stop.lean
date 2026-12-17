import Statements.LowPortions
import Proofs.Upper.WeightedTotals.Theorem

/-! Stop at the first low cut. Until the incident step, use
one common-floor word. A single step can omit all tests. -/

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
variable {e₀ f₀ f₁ j₁ b₁ : ℕ}
open Linear.Selection
variable {J₀ : Letter d B₀} {O : Finset (Fin d)}
    {Λ₀ : Finset (Fee d B₀)} {ls : List Unit}
variable {r₀ r₁ r₂ τ₀ θ κ : ℝ} {p₀ p₁ q₀ q₁ : List (Stock d)}
    {w' w'' : ℕ → ℝ} {v₁' v₂' : Stock d}
variable {h₀ h₁ : ℕ} {s₂ s₃ s₄ s₅ : List (Stock d)}

theorem Away.first (h : Away V T x (p++q) β h₀) : Away V T x p β h₀ :=
  fun _ hu => h _ (List.prefix_append_of_prefix hu)

theorem Away.last (h : Away V T x (p++q) β h₀) : Away V T (x+p.sum) q β h₀ := by
  intro u hu
  have h₁ := h (p++u) ((List.prefix_append_right_inj p).mpr hu)
  rwa [List.sum_append,← add_assoc] at h₁

def Counted (V : Space d) (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d))
    (β : ℝ) (N : ℕ) := ∃ n ≤ N, Pieces V T β x p n

namespace Counted

theorem relax (h : Counted V T x p β n) (hn : n ≤ k) : Counted V T x p β k := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi.trans hn,h⟩

theorem append (h : Counted V T x p β n) (h' : Counted V T (x+p.sum) q β k) :
    Counted V T x (p++q) β (n+k) := by
  obtain ⟨i,hi,h⟩ := h
  obtain ⟨j,hj,h'⟩ := h'
  exact ⟨_,Nat.add_le_add hi hj,h.append h'⟩

theorem isolated (ht : T.Nonempty) (hp : Ledger.Paid T x [z]) :
    Counted V T x [z] β 1 := by
  have he : (∅ : Finset (Fin d)) ⊂ T := Finset.empty_ssubset.mpr ht
  exact ⟨1,le_rfl,.cons (p := [z]) (q := []) (by simp)
    (.inr ⟨_,he,by simpa using hp.isolated⟩) (.nil _)⟩

theorem floor (hf : RankFloor V T x p β) : Counted V T x p β 1 := by
  by_cases he : p = []
  · subst p
    exact ⟨0,by decide,.nil _⟩
  exact ⟨1,le_rfl,by
    simpa only [List.append_nil] using
      (Pieces.cons he (.inl hf) (Pieces.nil (V := V) (T := T) (α := β) (x+p.sum)))⟩

end Counted

theorem first_low (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (U : ℝ) :
    ∃ u v, p = u++v ∧
      (∀ s, s <+: u → s ≠ u → U < mass T (x+s.sum)) ∧
      (v = [] ∨ mass T (x+u.sum) ≤ U) := by
  induction p generalizing x with
  | nil => exact ⟨[],[],rfl,by simp,.inl rfl⟩
  | cons z p ih =>
    by_cases h : mass T x ≤ U
    · exact ⟨[],_,rfl,by simp,.inr (by simpa using h)⟩
    obtain ⟨u,v,rfl,hu,hv⟩ := ih (x+z)
    refine ⟨z::u,v,rfl,?_,by simpa [add_assoc] using hv⟩
    intro s hs hn
    rcases List.prefix_cons_iff.mp hs with rfl|⟨w,rfl,hw⟩
    · simpa using lt_of_not_ge h
    simpa [add_assoc] using hu w hw (fun he => hn (by rw [he]))

theorem high_prefix (ht : T.Nonempty) (hp : Ledger.Paid T x p) (ha : Away V T x p β h₀) :
    ∃ u v, p = u++v ∧ Counted V T x u β 2 ∧ (v = [] ∨ mass T (x+u.sum) ≤ h₀ * β) := by
  obtain ⟨u,v,rfl,hu,hv⟩ := first_low T x p (h₀ * β)
  refine ⟨u,v,rfl,?_,hv⟩
  cases u using List.reverseRecOn with
  | nil => exact ⟨0,by decide,.nil _⟩
  | append_singleton u z =>
    have hh : RankFloor V T x u β := by
      intro S hs he w hw
      have hw' : w <+: u ++ [z] := List.prefix_append_of_prefix hw
      have hne : w ≠ u++[z] := by
        intro heq
        have hh := hw.length_le
        rw [heq,List.length_append,List.length_singleton] at hh
        omega
      exact ha.first _ hw' (hu _ hw' hne) S hs he
    exact (Counted.floor hh).append (Counted.isolated ht hp.first.last)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
