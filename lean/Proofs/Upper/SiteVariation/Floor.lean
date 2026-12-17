import Statements.SiteVariation
import Proofs.Upper.SiteNesting.Theorem
import Mathlib.Data.Real.Archimedean

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v : Span} {t a b j n h : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}
  {p : O → ℕ → ℝ} {D R : ℝ}

namespace Span

theorem rising.sub (h : s.rising z f) (hr : r.inside s) : r.rising z f :=
  fun _ ht => h _ (hr.links ht)

theorem calm.sub (h : s.calm z f R) (hr : r.inside s) : r.calm z f R :=
  fun _ ha _ ht => h _ (hr.times ha) _ (hr.times ht)

theorem rising.le (h : s.rising z f) (ha : a ∈ s.times) (ht : t ∈ s.times)
    (he : label z a = label z t) (hl : a ≤ t) : f a ≤ f t :=
  along (R := fun a t => f a ≤ f t) ha ht hl (fun _ => le_rfl)
    (fun _ _ _ => le_trans) (fun _ hi h₁ h₂ => h _ hi (of_label_eq he h₁ h₂))

theorem calm.abs (h : s.calm z f R) (ha : a ∈ s.times) (ht : t ∈ s.times)
    (he : label z a = label z t) : |f a - f t| ≤ R :=
  abs_le.mpr ⟨by linarith only [h t ht a ha he.symm],h a ha t ht he⟩

def jump (f : ℕ → ℝ) (D : ℝ) (t : ℕ) := ⌊f t / D⌋ ≠ ⌊f (t+1) / D⌋

def tighten (z : ℕ → Prop) (f : ℕ → ℝ) (D : ℝ) (t : ℕ) := z t ∨ jump f D t

theorem same_floor (hle : a ≤ t) (he : label (tighten z f D) a = label (tighten z f D) t) :
    ⌊f a / D⌋ = ⌊f t / D⌋ := by
  induction t,hle using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hh : ¬tighten z f D j := of_label_eq he hj (Nat.lt_succ_self _)
    have hk : ¬jump f D j := fun h => hh (.inr h)
    exact (ih (he.trans (label_edge.mpr hh).symm)).trans (not_not.mp hk)

theorem tightened (s : Span) (z : ℕ → Prop) (f : ℕ → ℝ) (hd : 0 < D) :
    s.calm (tighten z f D) f D := by
  intro a _ t _ he
  have hf : ⌊f a / D⌋ = ⌊f t / D⌋ := by
    rcases le_total a t with h|h
    · exact same_floor h he
    · exact (same_floor h he.symm).symm
  have h₁ := Int.lt_floor_add_one (f a / D)
  rw [hf] at h₁
  rw [← div_le_one hd,sub_div]
  linarith only [h₁,Int.floor_le (f t / D)]

theorem floor_step (hd : 0 < D) (he : f t ≤ f (t+1)) :
    (if jump f D t then (1:ℝ) else 0) ≤ (⌊f (t+1)/D⌋ : ℝ) - (⌊f t/D⌋ : ℝ) := by
  have hu := Int.floor_mono (div_le_div_of_nonneg_right he hd.le)
  split
  · next hj =>
    have hv : ⌊f t / D⌋ + 1 ≤ ⌊f (t+1) / D⌋ := Int.add_one_le_iff.mpr (lt_of_le_of_ne hu hj)
    rw [le_sub_iff_add_le']
    exact_mod_cast hv
  · exact sub_nonneg.mpr (by exact_mod_cast hu)

end Span

end VASS.Ordinary.Travel.Pricing
