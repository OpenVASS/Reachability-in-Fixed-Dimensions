import Proofs.Upper.DonorChoices.Test

/-! The first donor of the shortest complete suffix is
stored on failure. All the remaining visits use the
smaller alphabet, with the old comparison distances. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}

theorem donor_miss (h : FirstRules G A H Z T B U β P L J N c r e f s g t₀ μ)
    (hx : x-y ∈ silentSpace H A.waiting)
    (hv : Visits G A a (b+1) (cs++ds)) (hp : PoolsAt G A (cs++ds))
    (hc : Subcones Z.cone (cs++ds)) (hl : (cs++ds).length ≤ L+1)
    (hz : Z.Ready G A (silentSpace H A.waiting) T x a b (moves (cs++ds)) L)
    (hq : Ledger.Paid T x (moves (cs++ds)))
    (hf : RankFloor (silentSpace H A.waiting) T x (moves (cs++ds)) β)
    (hm : mass T x + ((selectionCost t₀ 3 1 L : ℝ)+1)*travel T (moves (cs++ds)) ≤ U)
    (hi : Visits G A a (i+1) cs) (hn : cs ≠ []) (he : i ≤ A.word.length)
    (ho : Uses (mark (silentSpace H A.waiting) y) Ω' ds)
    (ih : OnMarks G A H Z T y U β L J N c r s t₀ μ Ω')
    (hR : Monotone R₀) (hfail : ¬ AllRaised G A (R₀ 0) i) :
    (Z.part (units L (cs++ds).length)).Choice G A (silentSpace H A.waiting) T x a b
      (moves (cs++ds)) c (r-1) μ R₀ (Ω'.card + donorTests d P s N)
      (donorSites J N L + (cs++ds).length) := by
  obtain ⟨j,h₁,h₂⟩ := hv.divide
  obtain rfl := end_eq h₁ hi
  obtain ⟨_,hpr⟩ := hp.divide
  have hb := h₂.le
  have hlen := List.length_pos_of_ne_nil hn
  have hs : OfferedList G A a i (moves cs) := hi.source (hi.nonnil hn)
  rw [moves_append] at hz hq hf hm ⊢
  rw [List.length_append] at hl ⊢
  have hz' := part_ready (x := x) hz le_rfl (show i ≤ b by omega) (by simp)
    (omit_right (hc.right.total h₂))
  have hleft := failed_donors h hR he hfail hs hq.first hz' hlen (by omega)
  by_cases hem : ds = []
  · subst ds
    have he' : i = b := Nat.succ.inj (end_eq (.nil _) h₂)
    subst i
    simp only [moves_nil,List.append_nil,List.length_nil,Nat.add_zero]
    exact hleft.relax (Nat.zero_le _) (fun _ => le_rfl)
      (fun _ => Nat.mul_le_mul_right _ (by omega))
  have hne := h₂.nonnil hem
  have hz'' := part_ready hz hi.le le_rfl
    (by simpa using visits_silent h.scene.space hi :
      x + (moves cs).sum - x ∈ silentSpace H A.waiting) (omit_left (hc.left.total hi))
  have hright := ih (advance h.scene hs hx) (by omega) h₂ hpr hc.right ho (by omega)
    hz'' hq.last (rank_floor_split hf).2 (remaining_mass hm) R₀ hR
  have hboth := hleft.append hright h.trial.increasing hR
    (units_nonneg ..) (units_nonneg ..) (Nat.le_succ _)
  rw [units_add]
  exact hboth.relax (by omega) (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ (by omega))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
