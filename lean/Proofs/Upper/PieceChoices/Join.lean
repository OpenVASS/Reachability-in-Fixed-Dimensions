import Statements.PieceChoices
import Proofs.Upper.PieceWords.Theorem
import Proofs.Upper.LocalGap.Theorem

/-! Insist on nonempty closed subranges. When the tail is
empty the single call gets just its own unit of credit. -/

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

theorem Pieces.empty (h : Pieces V T α x [] n) : n = 0 := by
  generalize he : ([] : List (Stock d)) = p at h
  cases h with
  | nil => rfl
  | cons hn => exact (hn (List.append_eq_nil_iff.mp he.symm).1).elim

theorem pieces_plan (hg : cycleSpace G ≤ H) (hab : a ≤ b)
    (hc : AtCuts G A a (b+1) p) (hz : Z.Ready G A (silentSpace H A.waiting) T x a b p L)
    (hp : Ledger.Paid T x p) (hr : Roof T x p U) (ht : travel T p ≤ U)
    (hw : Pieces (silentSpace H A.waiting) T α x p n)
    (hm : Monotone μ) (hR : Monotone R₀)
    (h : PieceRule G A (silentSpace H A.waiting) Z T α U a b L N c j k μ R₀) :
    (Z.part (units N n)).Choice G A (silentSpace H A.waiting) T x a b p c j μ R₀ (n*k) n := by
  induction hw generalizing a b with
  | nil =>
    have he := hc.length
    simp at he
    omega
  | @cons x p q n hne hy hq ih =>
    have hu : 1/(N+1:ℝ) = units N 1 := by simp [Reservation.units]
    by_cases he : q = []
    · subst q
      have hn : n = 0 := hq.empty
      subst n
      rw [List.append_nil] at hc hz hp hr ht ⊢
      simpa only [hu,Nat.zero_add,Nat.one_mul] using h le_rfl hab le_rfl hc hz hp
        (by simpa using hr [] List.nil_prefix) ht hy
    obtain ⟨l,hl,hr'⟩ := hc.divide
    have h₀ := hl.length
    have h₁ := hr'.length
    have h₂ := List.length_pos_of_ne_nil hne
    have h₃ := List.length_pos_of_ne_nil he
    have hla : a < l := by omega
    have hlb : l ≤ b := by omega
    have ho := hl.offered le_rfl (by omega : l ≤ b+1) hab
    have hv := sum_mem_space (silent_offers hg ho)
    have hleft := hz.left (by omega : l-1 ≤ b) (hr'.offered hla.le le_rfl hab)
    have hright := hz.right hla.le ho hv
    have hleft' : AtCuts G A a (l-1+1) p := by rwa [Nat.sub_add_cancel (by omega)]
    have hf := h le_rfl (by omega) (by omega) hleft' hleft hp.first
      (by simpa using (split_roof hr).1 [] List.nil_prefix) (first_travel ht) hy
    rw [hu] at hf
    have hs := ih hlb hr' hright hp.last (split_roof hr).2 (last_travel ht)
      fun ha => h (hla.le.trans ha)
    rw [show n+1 = 1+n by omega,Nat.add_mul,Nat.one_mul,units_add]
    exact hf.append hs hm hR (units_nonneg ..) (units_nonneg ..) (by omega)

theorem piece_choices : PieceChoices := by
  intro d a b L N c j k n G A H Z T x p α U μ R V hg hab hc hz hp hr ht hw hn hm hR h
  exact (pieces_plan hg hab hc hz hp hr ht hw hm hR h).widen hz (units_nonneg ..) (units_le hn)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
