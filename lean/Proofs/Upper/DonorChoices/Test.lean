import Statements.DonorChoices
import Proofs.Upper.DonorRenewal.Theorem

/-! The complete-section test precedes any retention. On
failure the prefix has no pending obligations, and storage
uses its input word with a share proportional to its length. -/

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

theorem reserved_trial (hR : Monotone R₀)
    (hs : ∀ R : ℕ → ℕ, Monotone R → (∀ i, AllRaised G A (R i) l) →
      Z.Choice G A V T x a b m c j μ R k n)
    (hf : ∀ R : ℕ → ℕ, Monotone R → ¬ AllRaised G A (R 0) l →
      Z.Choice G A V T x a b m c j μ R k n) :
    Z.Choice G A V T x a b m c j μ R₀ (k+1) n := by
  intro s t z hw
  rw [show k+1+z = k+z+1 by omega] at hw
  have hh := StockPath.bisect _ _ _ _ hw
  let v := s + Scan.width d (k+z)
  by_cases h : AllRaised G A (R₀ v) l
  · obtain ⟨i,l,⟨hi,hl,hw'⟩,hp⟩ := hs (fun j => R₀ (min j v))
      (fun _ _ he => hR (min_le_min_right _ he))
      (fun _ _ hi => (h _ hi).lower (hR (min_le_right ..))) s v z le_rfl
    have h₁ : i ≤ v := ((Nat.le_add_right ..).trans hw').trans hl
    have h₂ : v ≤ t := (Nat.le_add_right ..).trans hh
    simp only [min_eq_left h₁,min_eq_left hl] at hp
    exact ⟨i,l,⟨hi,hl.trans h₂,hw'⟩,hp⟩
  obtain ⟨i,l,⟨hi,hl,hw'⟩,hp⟩ := hf (fun j => R₀ (max j v))
    (fun _ _ he => hR (max_le_max_right _ he)) (by simpa using h) v t z hh
  have h₁ : v ≤ l := hi.trans ((Nat.le_add_right ..).trans hw')
  simp only [max_eq_left hi,max_eq_left h₁] at hp
  exact ⟨i,l,⟨(Nat.le_add_right ..).trans hi,hl,hw'⟩,hp⟩

theorem remaining_mass (h : mass T x + ((k:ℝ)+1)*travel T (p++q) ≤ U) :
    mass T (x+p.sum) + ((k:ℝ)+1)*travel T q ≤ U := by
  have he : mass T p.sum ≤ travel T p :=
    mass_le fun i _ => (le_abs_self _).trans (Ledger.abs_sum p i)
  have hm := le_mul_of_one_le_left (travel_nonneg T p)
    (by simp : (1:ℝ) ≤ k+1)
  rw [mass_add]
  rw [travel_append,mul_add,← add_assoc] at h
  exact (add_le_add (add_le_add le_rfl (he.trans hm)) le_rfl).trans h

theorem failed_donors (h : FirstRules G A H Z T B U β P L J N c r e f s g t₀ μ)
    (hR : Monotone R₀) (he : b ≤ A.word.length) (hf : ¬ AllRaised G A (R₀ 0) b)
    (ho : OfferedList G A a b m) (hq : Ledger.Paid T x m)
    (hz : Z.Ready G A (silentSpace H A.waiting) T x a b m L)
    (hn : 1 ≤ n) (hn' : n ≤ L+1) :
    (Z.part (units L n)).Choice G A (silentSpace H A.waiting) T x a b m
      c (r-1) μ R₀ 0 1 := by
  intro s t z hw
  rw [Nat.zero_add] at hw
  refine ⟨s,t,⟨le_rfl,le_rfl,hw⟩,?_⟩
  rw [one_mul]
  have hl := Reservation.square_le (creditSize J)
  have hz' := (hz.units hn hn').mono ((h.sizes.trans (creditSize_ge J)).trans hl)
  exact Reservation.failed_plan h.trial.index h.trial.joint.2 (scene_mono h.trial.scene hl)
    (h.trial.small.mono hl) h.trial.range he hf ho hq hz'
    ((h.trial.stored _).trans (h.trial.increasing (hR (Nat.zero_le _))))

def OnMarks (G : List (Arc d)) (A : Chunk d) (H : Space d) (Z : Reservation d)
    (T : Finset (Fin d)) (y : Stock d) (U β : ℝ)
    (L J N c r s t : ℕ) (μ : ℕ → ℕ) (Ω : Finset (Mark d P)) : Prop :=
  ∀ {a b : ℕ} {x : Stock d} {cs : List (Visit d P)},
    let V := silentSpace H A.waiting
    x-y ∈ V → a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    Uses (mark V y) Ω cs → cs.length ≤ L+1 → Z.Ready G A V T x a b (moves cs) L →
    Ledger.Paid T x (moves cs) → RankFloor V T x (moves cs) β →
    mass T x + ((selectionCost t 3 1 L : ℝ)+1)*travel T (moves cs) ≤ U →
    ∀ R : ℕ → ℕ, Monotone R →
    (Z.part (units L cs.length)).Choice G A V T x a b (moves cs) c (r-1) μ R
      (Ω.card + donorTests d P s N) (donorSites J N L + cs.length)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
