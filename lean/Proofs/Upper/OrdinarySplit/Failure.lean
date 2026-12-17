import Proofs.Upper.OrdinarySplit.Rates

/-! On failure store through the first visit of the shortest
complete suffix. All later visits use a smaller alphabet. -/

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

def AskAfter (G : List (Arc d)) (A : Chunk d) (H : Space d) (T : Finset (Fin d))
    (y : Stock d) (L w c r : ℕ) (μ R : ℕ → ℕ) (Ω : Finset (Mark d P)) : Prop :=
  ∀ {a b : ℕ} {x : Stock d} {cs : List (Visit d P)} {α : ℝ},
    x-y ∈ silentSpace H A.waiting → a ≤ b → Visits G A a (b+1) cs →
    Uses (mark (silentSpace H A.waiting) y) Ω cs → cs.length ≤ L+1 →
    Ledger.Paid T x (moves cs) → 0 ≤ α → Ledger.Floor T x (moves cs) α →
    travel T (moves cs) ≤ (price w L : ℝ)*α →
    Choice G A T x a b (moves cs) c (r-1) μ R Ω.card (pieces L w+cs.length)

theorem after_failure (hr : 3 ≤ r) (ih : Joint e c (r-1)) (sc : Scene G A H L)
    (hd : After r (rankOn H A.waiting) (silentSpace H A.waiting) T)
    (ht : Rates d L P e (pieces L w₀) μ) (hR : Monotone R₀)
    (hx : x-y ∈ silentSpace H A.waiting)
    (hu : Visits G A a (F.last+1) cs) (hne : cs ≠ []) (hF : F.Valid G A)
    (hv : Visits G A (F.last+1) (b+1) ds)
    (hrule : AskAfter G A H T y L w₀ c r μ R₀ Ω')
    (ho : Uses (mark (silentSpace H A.waiting) y) Ω' ds)
    (hl : (cs++ds).length ≤ L+1)
    (hp : Ledger.Paid T x (moves cs++moves ds))
    (hα : 0 ≤ α) (hf : Ledger.Floor T x (moves cs++moves ds) α)
    (hm : travel T (moves cs++moves ds) ≤ (price w₀ L : ℝ)*α)
    (hz : s₀ + Scan.width d (Ω'.card+z) ≤ t₀) (hfail : ¬AllRaised G A (R₀ s₀) F.last) :
    ∃ i l, WindowLeft d s₀ t₀ z i l ∧
      Plan G A T x a b (moves cs++moves ds) c (r-1)
        ((pieces L w₀+(cs++ds).length)*μ (R₀ i)) (μ (R₀ i)) (R₀ l) := by
  have h₀ := List.length_pos_of_ne_nil hne
  have hsrc : OfferedList G A a F.last (moves cs) := hu.source (hu.nonnil hne)
  have h₁ (i l : ℕ) (hi : s₀ ≤ i) :
      Plan G A T x a F.last (moves cs) c (r-1) (μ (R₀ i)) (μ (R₀ i)) (R₀ l) :=
    failed hr ih.1 sc hd hF.end_le hfail hsrc hp.first
      ((ht.failure _).trans (ht.increasing (hR hi)))
  by_cases he : ds = []
  · subst ds
    have hb : b = F.last := Nat.succ.inj (end_eq hv (.nil _))
    subst b
    rw [moves_nil,List.append_nil,List.append_nil]
    exact ⟨s₀,t₀,⟨le_rfl,le_rfl,(Nat.add_le_add_left
      (Scan.width_mono d (Nat.le_add_left ..)) _).trans hz⟩,
      (h₁ _ _ le_rfl).relax le_rfl (Nat.le_mul_of_pos_left _ (by omega)) le_rfl le_rfl⟩
  rw [List.length_append] at hl ⊢
  have hb := Nat.le_of_lt_succ (hv.nonnil he)
  obtain ⟨i,l,hw,h₂⟩ := hrule (advance sc hsrc hx) hb hv ho (by omega)
    hp.last hα hf.last (last_travel hm) _ _ _ hz
  refine ⟨i,l,hw,((h₁ i l hw.1).append h₂ (Nat.le_succ _)).relax le_rfl ?_ le_rfl le_rfl⟩
  rw [Nat.add_comm,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
