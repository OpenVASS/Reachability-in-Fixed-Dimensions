import Statements.GreedyPieces
import Proofs.Upper.LocalControl.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}

namespace Cuts

theorem good (Λ : Cuts) (ha : a < j) : (Λ.band a j).good := Λ.sorted ha

theorem valid (Λ : Cuts) (j) : (Λ.piece j).good := Λ.good (Nat.lt_succ_self _)

theorem more_good (Λ : Cuts) (j) : (Λ.more j).good :=
  Nat.lt_succ_of_lt (Λ.sorted (Nat.lt_succ_self j))

theorem mem_band : t ∈ (Λ.band a j).times ↔ Λ.time a ≤ t ∧ t < Λ.time j := mem_times

theorem mem_piece : t ∈ (Λ.piece j).times ↔ Λ.time j ≤ t ∧ t < Λ.time (j+1) := mem_times

theorem mem_more : t ∈ (Λ.more j).times ↔ Λ.time j ≤ t ∧ t ≤ Λ.time (j+1) :=
  mem_times.trans (and_congr_right' Nat.lt_succ_iff)

theorem sub (Λ : Cuts) (ha : l ≤ a) (hj : j ≤ u₁) :
    (Λ.band a j).inside (Λ.band l u₁) :=
  ⟨Λ.sorted.monotone ha,Λ.sorted.monotone hj⟩

theorem piece_sub (Λ : Cuts) (hl : l ≤ j) (hu : j < u₁) :
    (Λ.piece j).inside (Λ.band l u₁) := Λ.sub hl hu

theorem more_sub (Λ : Cuts) (hl : l ≤ j) (hu : j+1 < u₁) :
    (Λ.more j).inside (Λ.band l u₁) :=
  ⟨Λ.sorted.monotone hl,Λ.sorted hu⟩

theorem piece_more (Λ : Cuts) (j) : (Λ.piece j).inside (Λ.more j) :=
  ⟨le_rfl,Nat.le_succ _⟩

theorem injective (Λ : Cuts) : Function.Injective Λ.piece :=
  fun _ _ h => Λ.sorted.injective (congrArg lo h)

theorem unique (ha : t ∈ (Λ.piece a).times) (hj : t ∈ (Λ.piece j).times) : a = j := by
  obtain ⟨ha,ha'⟩ := mem_piece.mp ha
  obtain ⟨hj,hj'⟩ := mem_piece.mp hj
  exact le_antisymm (Nat.le_of_lt_succ (Λ.sorted.lt_iff_lt.mp (ha.trans_lt hj')))
    (Nat.le_of_lt_succ (Λ.sorted.lt_iff_lt.mp (hj.trans_lt ha')))

theorem locate (ht : t ∈ (Λ.band a j).times) :
    ∃ i ∈ Ico a j, t ∈ (Λ.piece i).times := by
  obtain ⟨hl,hu⟩ := mem_band.mp ht
  clear ht
  have he : a ≤ j := (Λ.sorted.lt_iff_lt.mp (hl.trans_lt hu)).le
  induction j,he using Nat.le_induction with
  | base => exact False.elim (hu.not_ge hl)
  | succ j he ih =>
    rcases lt_or_ge t (Λ.time j) with h|h
    · obtain ⟨i,hi,ht⟩ := ih h
      exact ⟨i,mem_Ico.mpr ⟨(mem_Ico.mp hi).1,Nat.lt_succ_of_lt (mem_Ico.mp hi).2⟩,ht⟩
    exact ⟨j,mem_Ico.mpr ⟨he,Nat.lt_succ_self _⟩,mem_piece.mpr ⟨h,hu⟩⟩

theorem divides (Λ : Cuts) (a j) :
    (Λ.band a j).divides ((Ico a j).image Λ.piece) := by
  constructor
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact ⟨Λ.valid i,Λ.piece_sub (mem_Ico.mp hi).1 (mem_Ico.mp hi).2⟩
  intro t ht
  obtain ⟨i,hi,hm⟩ := locate ht
  refine ⟨_,⟨mem_image_of_mem _ hi,hm⟩,?_⟩
  rintro r ⟨hr,ht'⟩
  obtain ⟨k,_,rfl⟩ := mem_image.mp hr
  exact congrArg _ (unique ht' hm)

theorem sum (Λ : Cuts) (a j) (f : ℕ → ℝ) :
    (∑ i ∈ Ico a j, (Λ.piece i).total f) = (Λ.band a j).total f := by
  have he := (Λ.divides a j).total f
  rw [sum_image Λ.injective.injOn] at he
  exact he

theorem range_sum (Λ : Cuts) (n) (f : ℕ → ℝ) :
    (∑ i ∈ range n, (Λ.piece i).total f) = (Λ.band 0 n).total f := by
  simpa using Λ.sum 0 n f

end Cuts

end VASS.Ordinary.Travel.Pricing
