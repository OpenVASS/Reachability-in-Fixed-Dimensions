import Proofs.Upper.GreedyPieces.Intervals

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

namespace Partition

theorem next_time (h : ∀ t ∈ s.times, ok ⟨t,t+1⟩) (t : ℕ) :
    ∃ a, t < a ∧ (t ∈ s.times →
      a ≤ s.hi ∧ ok ⟨t,a⟩ ∧ (a < s.hi → ¬ok ⟨t,a+1⟩)) := by
  by_cases ht : t ∈ s.times
  · let S := (Ioc t s.hi).filter fun a => ok ⟨t,a⟩
    have hn : S.Nonempty := ⟨t+1,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨Nat.lt_succ_self _,(mem_times.mp ht).2⟩,h t ht⟩⟩
    have hm := mem_filter.mp (S.max'_mem hn)
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hm.1
    exact ⟨_,ha,fun _ => ⟨hb,hm.2,fun e h' => Nat.not_succ_le_self _ (S.le_max' _
      (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.lt_succ_of_lt ha,e⟩,h'⟩))⟩⟩
  exact ⟨t+1,Nat.lt_succ_self _,fun e => (ht e).elim⟩

theorem build (hs : s.good) (h : ∀ t ∈ s.times, ok ⟨t,t+1⟩) :
    ∃ Λ n, Partition s ok Λ n := by
  choose e he h' using next_time h
  let time : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) s.lo (fun _ a => e a)
  have h0 : time 0 = s.lo := rfl
  have hstep (j) : time (j+1) = e (time j) := rfl
  have hm : StrictMono time := strictMono_nat_of_lt_succ (fun i => he (time i))
  have hn : ∃ n, s.hi ≤ time n := by
    have hf (j) : j ≤ time j := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (he _))
    exact ⟨s.hi,hf s.hi⟩
  letI : DecidablePred (fun j => s.hi ≤ time j) := fun _ => Nat.decLe _ _
  let n := Nat.find hn
  have hd : s.hi ≤ time n := Nat.find_spec hn
  have hmem (j) (hj : j < n) : time j ∈ s.times :=
    mem_times.mpr ⟨h0.ge.trans (hm.monotone (Nat.zero_le _)),lt_of_not_ge (Nat.find_min hn hj)⟩
  have hend : time n = s.hi := by
    have hp : 0 < n := by
      by_contra! h₀
      rw [Nat.eq_zero_of_le_zero h₀,h0] at hd
      exact hs.not_ge hd
    have hl : time (n-1+1) ≤ s.hi := (h' _ (hmem _ (by omega : n-1 < n))).1
    rw [Nat.sub_add_cancel hp] at hl
    exact hl.antisymm hd
  refine ⟨⟨time,hm⟩,n,Span.ext h0 hend,fun i hi => (h' _ (hmem i hi)).2.1,?_⟩
  intro j hj
  have hl := (mem_times.mp (hmem _ hj)).2
  rw [hstep] at hl
  exact (h' _ (hmem j (by omega))).2.2 hl

theorem lo (ho : Partition s ok Λ n) : Λ.time 0 = s.lo := congrArg Span.lo ho.cover
theorem hi (ho : Partition s ok Λ n) : Λ.time n = s.hi := congrArg Span.hi ho.cover

theorem pos (ho : Partition s ok Λ n) (hs : s.good) : 0 < n :=
  Λ.sorted.lt_iff_lt.mp (by rw [ho.lo,ho.hi]; exact hs)

theorem band (ho : Partition s ok Λ n) (hj : j ≤ n) (a : ℕ) : (Λ.band a j).inside s :=
  ho.cover ▸ Λ.sub (Nat.zero_le a) hj

theorem piece (ho : Partition s ok Λ n) (hj : j < n) : (Λ.piece j).inside s :=
  ho.band hj j

theorem more (ho : Partition s ok Λ n) (hj : j+1 < n) : (Λ.more j).inside s :=
  ho.cover ▸ Λ.more_sub (Nat.zero_le j) hj

theorem divides (ho : Partition s ok Λ n) : s.divides ((range n).image Λ.piece) := by
  rw [← ho.cover]
  simpa using Λ.divides 0 n

theorem sum (ho : Partition s ok Λ n) (f : ℕ → ℝ) :
    (∑ j ∈ range n, (Λ.piece j).total f) = s.total f :=
  (Λ.range_sum n f).trans (congrArg (fun r : Span => r.total f) ho.cover)

end Partition

end VASS.Ordinary.Travel.Pricing
