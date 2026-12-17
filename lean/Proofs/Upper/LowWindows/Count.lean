import Proofs.Upper.LowWindows.Starts

/-! Between consecutive low starts a reading rises by at least
s. Charge that rise to the physical variation. To count the
failures, order just their starts and apply FL to that family. -/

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

theorem prefix_travel (T : Finset (Fin d)) (hp : p <+: q) :
    travel T p ≤ travel T q := by
  obtain ⟨u,rfl⟩ := hp
  rw [travel_append]
  exact le_add_of_nonneg_right (travel_nonneg ..)

theorem between_prefix (p : List (Stock d)) (h : i ≤ j) : p.take i <+: p.take j :=
  List.prefix_take_iff.mpr ⟨List.take_prefix ..,(List.length_take_le ..).trans h⟩

theorem level_change (R : Finset (Fin d)) (x : Stock d) (p : List (Stock d))
    (h : i ≤ j) :
    |levelAt R x p j - levelAt R x p i| + travel Finset.univ (p.take i) ≤
      travel Finset.univ (p.take j) := by
  obtain ⟨q,hq⟩ := between_prefix p h
  have h₁ := prefix_mass (List.prefix_refl q) R (x+(p.take i).sum)
  have h₂ : travel R q ≤ travel Finset.univ q :=
    mass_mono (Finset.subset_univ _) (fun _ _ => expense_nonneg ..)
  rw [levelAt,levelAt,← hq,List.sum_append,← add_assoc,travel_append,add_comm]
  exact add_le_add le_rfl (h₁.trans h₂)

theorem low_count (hs : 0 < s) (ht : travel Finset.univ p ≤ M*s)
    (h : ∀ i ∈ E₀, StartLow (levelAt R x p) s i) : E₀.card ≤ M+1 := by
  let r := E₀.orderEmbOfFin rfl
  have hr (i : Fin E₀.card) := h _ (E₀.orderEmbOfFin_mem rfl i)
  have hstep (i j : Fin E₀.card) (hij : i < j) :
      travel Finset.univ (p.take (r i)) + s ≤ travel Finset.univ (p.take (r j)) := by
    obtain ⟨k,hik,hkj,hk⟩ := (hr j).2 _ (r.strictMono hij) (hr i).1
    have hh := (level_change R x p hik.le).trans
      (prefix_travel Finset.univ (between_prefix p hkj.le))
    have hi : levelAt R x p (r i) < s := (hr i).1
    linarith only [hi,hk,hh,le_abs_self (levelAt R x p k - levelAt R x p (r i))]
  have hle (k) (hk : k < E₀.card) :
      (k:ℝ) * s ≤ travel Finset.univ (p.take (r ⟨k,hk⟩)) := by
    induction k with
    | zero => simpa using travel_nonneg Finset.univ (p.take (r ⟨0,hk⟩))
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add (ih (by omega)) le_rfl).trans
        (hstep ⟨k,by omega⟩ ⟨k+1,hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  by_contra! hbig
  have hfalse := (hle (M+1) hbig).trans ((prefix_travel _ (List.take_prefix ..)).trans ht)
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hfalse
  linarith only [hfalse,hs]

theorem failure_count (hc : LiftAt c) (hm : Market G A V I D a b)
    (hp : AtCuts G A a b p) (hpay : Ledger.Paid T x p)
    (hr : R ⊆ T) (he : rankOn V R = rankOn V T) (hs : 0 < s)
    (h : ∀ i ∈ E₀, StartLow (levelAt R x p) s i ∧
      LastLow (levelAt R x p) s p.length i (f i))
    (hn : ∀ i ∈ E₀, ¬ CanRaise G A I T R x a b p s (price c (D+1)) i (f i)) :
    E₀.card ≤ price c (D+1) := by
  let r := E₀.orderEmbOfFin rfl
  have hh (i : Fin E₀.card) := h _ (E₀.orderEmbOfFin_mem rfl i)
  by_contra! hbig
  have sep (i j : Fin E₀.card) (hij : i < j) :
      ∃ t, f (r i) < t ∧ t < r j ∧ s ≤ levelAt R x p t := by
    obtain ⟨t,ht,hj,hl⟩ := separate_low (hh i).1 (hh j).1 (r.strictMono hij) (hh i).2
    exact ⟨t,ht,hj,by linarith only [hs,hl]⟩
  obtain ⟨i,hi⟩ := hc G A V I T R x p s r (fun i => f (r i)) hm hp hpay hr he hs
    (fun i => ⟨(hh i).2.1,(hh i).2.2.1⟩) sep hbig
  exact hn _ (E₀.orderEmbOfFin_mem rfl i) hi

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
