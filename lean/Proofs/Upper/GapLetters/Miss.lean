import Statements.GapLetters
import Proofs.Upper.Optimization.Theorem
import Proofs.Upper.DonorChoices.Theorem

/-! A failed suffix test stores the whole input through that
visit. Only the remaining letters are tried again. Restricting
the stock to that suffix keeps the same affine distance. -/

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

theorem failed_prefix (h : LetterRules G A H T P D L e r c w₀ k n μ)
    (hD : Entry G A H Z P D L a b)
    (hR : Monotone R₀) (he : b ≤ A.word.length) (hf : ¬ AllRaised G A (R₀ 0) b)
    (ho : OfferedList G A a b m) (hq : Ledger.Paid T x m)
    (hz : Z.Ready G A (silentSpace H A.waiting) T x a b m L)
    (hn : 1 ≤ i) (hn' : i ≤ L+1) :
    (Z.part (units L i)).Choice G A (silentSpace H A.waiting) T x a b m
      c (r-1) μ R₀ 0 1 := by
  intro s t z hw
  rw [Nat.zero_add] at hw
  refine ⟨s,t,⟨le_rfl,le_rfl,hw⟩,?_⟩
  rw [one_mul]
  have hl : L ≤ expanded L := Reservation.square_le _
  exact Reservation.failed_plan h.index h.inherited (scene_mono h.scene hl)
    (hD.small.mono (hD.size.trans hl)) h.range he hf ho hq (hz.units hn hn')
    ((h.stored _).trans (h.increasing (hR (Nat.zero_le _))))

def OnLetters (G : List (Arc d)) (A : Chunk d) (H : Space d) (Z : Reservation d)
    (T : Finset (Fin d)) (D L r c w k n : ℕ) (μ : ℕ → ℕ)
    (Γ : Finset (Letter d P)) :=
  ∀ {a b : ℕ} {x : Stock d} {cs : List (Visit d P)},
    let V := silentSpace H A.waiting
    Entry G A H Z P D L a b → a ≤ b → Visits G A a (b+1) cs →
    PoolsAt G A cs → Subcones Z.cone cs → Uses Visit.letter Γ cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    let β := gap V T x
    0 < β → Roof T x (moves cs) (price w L * β) →
    travel T (moves cs) ≤ price w L * β →
    ∀ R, Monotone R → (Z.part (units L cs.length)).Choice G A V T x a b (moves cs)
      c (r-1) μ R (Γ.card+k) (n+cs.length)

theorem gap_shift (h : y-x ∈ V) : gap V T y = gap V T x := by
  have hh : Represents V T (y - (1:ℝ) • x) := ⟨_,h,fun _ _ => by simp⟩
  rw [gap_move zero_lt_one hh,one_mul]

theorem letter_miss (h : LetterRules G A H T P D L e r c w₀ k n μ)
    (hD : Entry G A H Z P D L a b)
    (hv : Visits G A a (b+1) (cs++ds)) (hp : PoolsAt G A (cs++ds))
    (hc : Subcones Z.cone (cs++ds)) (hl : (cs++ds).length ≤ L+1)
    (hz : Z.Ready G A (silentSpace H A.waiting) T x a b (moves (cs++ds)) L)
    (hq : Ledger.Paid T x (moves (cs++ds)))
    (hβ : 0 < β) (heq : β = gap (silentSpace H A.waiting) T x)
    (hr : Roof T x (moves (cs++ds)) (price w₀ L * β))
    (ht : travel T (moves (cs++ds)) ≤ price w₀ L * β)
    (hi : Visits G A a (i+1) cs) (hn : cs ≠ []) (he : i ≤ A.word.length)
    (ho : Uses Visit.letter Γ ds)
    (ih : OnLetters G A H Z T D L r c w₀ k n μ Γ)
    (hR : Monotone R₀) (hfail : ¬ AllRaised G A (R₀ 0) i) :
    (Z.part (units L (cs++ds).length)).Choice G A (silentSpace H A.waiting) T x a b
      (moves (cs++ds)) c (r-1) μ R₀ (Γ.card + k) (n + (cs++ds).length) := by
  obtain ⟨j,h₁,h₂⟩ := hv.divide
  obtain rfl := end_eq h₁ hi
  have hb := h₂.le
  have hlen := List.length_pos_of_ne_nil hn
  have hs : OfferedList G A a i (moves cs) := hi.source (hi.nonnil hn)
  rw [moves_append] at hz hq hr ht ⊢
  rw [List.length_append] at hl ⊢
  have hz' := part_ready (x := x) hz le_rfl (show i ≤ b by omega) (by simp)
    (omit_right (hc.right.total h₂))
  have hleft := failed_prefix h (hD.interval rfl le_rfl (by omega) le_rfl) hR he hfail
    hs hq.first hz' hlen (by omega)
  by_cases hem : ds = []
  · subst ds
    have he' : i = b := Nat.succ.inj (end_eq (.nil _) h₂)
    subst i
    simp only [moves_nil,List.append_nil,List.length_nil,Nat.add_zero]
    exact hleft.relax (Nat.zero_le _) (fun _ => le_rfl)
      (fun _ => Nat.mul_le_mul_right _ (by omega))
  have hne := h₂.nonnil hem
  have hy : x + (moves cs).sum - x ∈ silentSpace H A.waiting := by
    simpa using visits_silent h.scene.space hi
  have hz'' := part_ready hz hi.le le_rfl hy (omit_left (hc.left.total hi))
  have he' := (gap_shift (T := T) hy).trans heq.symm
  have hright := ih (hD.interval rfl hi.le le_rfl le_rfl) (by omega) h₂ hp.divide.2
    hc.right ho (by omega) hq.last hz'' (by rwa [he'])
    (by rw [he'];exact (split_roof hr).2) (by rw [he'];exact last_travel ht) R₀ hR
  have hboth := hleft.append hright h.increasing hR
    (units_nonneg ..) (units_nonneg ..) (Nat.le_succ _)
  rw [units_add]
  exact hboth.relax (by omega) (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ (by omega))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
