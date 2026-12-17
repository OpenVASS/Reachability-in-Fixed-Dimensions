import Statements.LowWindows
import Proofs.Upper.CutLifts.Theorem

/-! Begin a window at the first cut strictly below s
after the last cut at or above 2s. The left portion of a
maximal interval before that first low is unnecessary. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}
variable {u v : ℕ → ℝ} {E₀ : Finset ℕ} {s : ℝ} {f : ℕ → ℕ}
    {good bad : Finset (Window d)} {w : Window d}

def StartLow (u : ℕ → ℝ) (s : ℝ) (i : ℕ) :=
  u i < s ∧ ∀ j < i, u j < s → ∃ t, j < t ∧ t < i ∧ 2*s ≤ u t

def LastLow (u : ℕ → ℝ) (s : ℝ) (n i j : ℕ) :=
  i ≤ j ∧ j ≤ n ∧ (∀ t, i ≤ t → t ≤ j → u t < 2*s) ∧ (j < n → 2*s ≤ u (j+1))

theorem last_low (hs : 0 < s) (hi : i ≤ n) (hl : u i < s) :
    ∃ j, LastLow u s n i j := by
  classical
  let S := (Finset.range (n+1)).filter (fun j => i ≤ j ∧ ∀ t, i ≤ t → t ≤ j → u t < 2*s)
  have hn : S.Nonempty := by
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_rfl,?_⟩⟩
    intro t ht ht'
    rw [← ht.antisymm ht']
    linarith only [hl,hs]
  let j := S.max' hn
  obtain ⟨hj,hij,hh⟩ := Finset.mem_filter.mp (S.max'_mem hn)
  refine ⟨j,hij,Nat.le_of_lt_succ (Finset.mem_range.mp hj),hh,?_⟩
  intro hjn
  by_contra! hlt
  have hm : j+1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ hjn),
      hij.trans (Nat.le_succ _),?_⟩
    intro t ht ht'
    rcases Nat.eq_or_lt_of_le ht' with rfl|h
    · exact hlt
    exact hh t ht (Nat.le_of_lt_succ h)
  have hle : j+1 ≤ j := S.le_max' _ hm
  omega

theorem begin_low (hs : 0 < s) (hl : u i < s) :
    ∃ j ≤ i, StartLow u s j ∧ ∀ t, j ≤ t → t ≤ i → u t < 2*s := by
  classical
  let Q (j : ℕ) := j ≤ i ∧ u j < s ∧ ∀ t, j ≤ t → t ≤ i → u t < 2*s
  have h : ∃ j, Q j := by
    refine ⟨i,le_rfl,hl,?_⟩
    intro t ht hti
    rw [← ht.antisymm hti]
    linarith only [hl,hs]
  let j := Nat.find h
  obtain ⟨hji,hu,hh⟩ := Nat.find_spec h
  refine ⟨j,hji,⟨hu,?_⟩,hh⟩
  intro k hk hlow
  by_contra! hnone
  have hq : Q k := by
    refine ⟨hk.le.trans hji,hlow,?_⟩
    intro t ht hti
    rcases ht.eq_or_lt with rfl|ht
    · linarith only [hlow,hs]
    rcases lt_or_ge t j with htj|htj
    · exact hnone t ht htj
    exact hh t htj hti
  exact hk.not_ge (Nat.find_min' h hq)

theorem separate_low (hi : StartLow u s i) (hj : StartLow u s j) (hij : i < j)
    (hh : LastLow u s n i k) :
    ∃ t, k < t ∧ t < j ∧ 2*s ≤ u t := by
  obtain ⟨t,hit,htj,ht⟩ := hj.2 _ hij hi.1
  have hkt : k < t := lt_of_not_ge fun h => ht.not_gt (hh.2.2.1 t hit.le h)
  exact ⟨t,hkt,htj,ht⟩

theorem windows_for (hs : 0 < s) (u : ℕ → ℝ) (n : ℕ) :
    ∃ (r : Finset ℕ) (f : ℕ → ℕ),
      (∀ i ∈ r, StartLow u s i ∧ LastLow u s n i (f i)) ∧
      ∀ j ≤ n, u j < s → ∃ i ∈ r, i ≤ j ∧ j ≤ f i := by
  classical
  let r := (Finset.range (n+1)).filter (StartLow u s)
  have hst (i) (hi : i ∈ r) : StartLow u s i := (Finset.mem_filter.mp hi).2
  have hn (i) (hi : i ∈ r) : i ≤ n :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  choose! f hf using fun (i) (hi : i ∈ r) => last_low hs (hn i hi) (hst i hi).1
  refine ⟨r,f,fun i hi => ⟨hst i hi,hf i hi⟩,?_⟩
  intro j hj hu
  obtain ⟨i,hij,hstart,hcut⟩ := begin_low hs hu
  have hi : i ∈ r := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hij.trans hj)),hstart⟩
  refine ⟨i,hi,hij,le_of_not_gt fun h => ?_⟩
  have hl := hf i hi
  exact (hl.2.2.2 (h.trans_le hj)).not_gt
    (hcut _ (hl.1.trans (Nat.le_succ _)) (Nat.succ_le_of_lt h))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
