import Proofs.Upper.GapLetters.Miss

/-! If the test succeeds, optimize just the earlier visits.
When the whole word is the shortest complete suffix, use an
empty plan at its first cut and spend no tests on the prefix. -/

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

theorem earlier_prefix (h : LetterRules G A H T P D L e r c w₀ k n μ)
    (hD : Entry G A H Z P D L a b)
    (hu : Visits G A a F.first cs)
    (hv' : Visits G A F.first (b+1) (F::ds))
    (hp : PoolsAt G A (cs++F::ds)) (hc : Subcones Z.cone (cs++F::ds))
    (hl : (cs++F::ds).length ≤ L+1)
    (hz : Z.Ready G A (silentSpace H A.waiting) T x a b (moves (cs++F::ds)) L)
    (hq : Ledger.Paid T x (moves (cs++F::ds)))
    (hβ : 0 < β) (heq : β = gap (silentSpace H A.waiting) T x)
    (hr : Roof T x (moves (cs++F::ds)) (price w₀ L * β))
    (ht : travel T (moves (cs++F::ds)) ≤ price w₀ L * β)
    (hR : Monotone R₀) :
    ∃ us p l, l ≤ F.first ∧ Changes T cs us p ∧
      (Z.part (units L (cs++F::ds).length)).Choice G A (silentSpace H A.waiting) T x a l
        (moves us) c (r-1) μ R₀ k n := by
  let Z' := Z.part (Reservation.units L (cs++F::ds).length)
  have hL : L ≤ expanded L := Reservation.square_le _
  have hlen : 1 ≤ (cs++F::ds).length := by simp;omega
  have hz' : Z'.Ready G A (silentSpace H A.waiting) T x a b (moves (cs++F::ds))
      (expanded L) := hz.units hlen hl
  by_cases hne : cs = []
  · subst cs
    refine ⟨[],[],a,hu.le,.nil,?_⟩
    intro p q z hw
    refine ⟨p,q,⟨le_rfl,le_rfl,(Nat.add_le_add_left
      (Scan.width_mono _ (Nat.le_add_left ..)) _).trans hw⟩,?_⟩
    apply NestedWindows.fixed Reservation.service_stable
    exact ⟨[],.nil le_rfl,Nat.zero_le _,hz'.funded.settles (.refl _),by
      rw [moves_append] at hq
      exact hq.first⟩
  have ha := hu.nonnil hne
  have hb := hv'.le
  rw [moves_append] at hz' hq hr ht
  have hz'' := part_ready (x := x) hz' le_rfl (show F.first-1 ≤ b by omega) (by simp)
    (omit_right (hc.right.total hv'))
  have hD' := hD.interval (Z' := Z') rfl le_rfl (by omega : F.first-1 ≤ b) hL
  have hu' : Visits G A a (F.first-1+1) cs := by rwa [Nat.sub_add_cancel (by omega)]
  have hm := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr
    (price.mono (le_refl w₀) hL)) hβ.le
  have hlen' : cs.length ≤ expanded L + 1 := by rw [List.length_append] at hl;omega
  obtain ⟨us,p,hc',hs⟩ := h.earlier hD' (by omega) hu' hp.divide.1 hc.left hlen' hq.first hz''
    (by rwa [←heq]) (by
      rw [←heq]
      exact fun _ hu => ((split_roof hr).1 _ hu).trans hm)
    (by rw [←heq];exact (first_travel ht).trans hm) R₀ hR
  exact ⟨us,p,_,Nat.sub_le _ _,hc',hs⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
