import Proofs.Upper.ExceptionalRepair.Append

/-! One floor piece between exceptional intervals. Isolate
at most one movement at each endpoint. Each exceptional
word uses the price estimate with no extra signed tests. -/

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
    {i₀ i₁ i₂ j₀ j₁ j₂ c₀ c₁ : ℕ} {u₀ v₀ : List (Stock d)}

theorem interior_count (ht : T.Nonempty) (hp : Ledger.Paid T x p)
    (h : ∀ R ⊆ T, rankOn V R = rankOn V T → ∀ u, u <+: p →
      0 < u.length → u.length < p.length → α ≤ mass R (x+u.sum)) :
    Counted V T x p α 3 := by
  cases p with
  | nil => exact ⟨0,by decide,.nil _⟩
  | cons z p =>
    cases p using List.reverseRecOn with
    | nil => exact (Counted.isolated ht hp).relax (by decide)
    | append_singleton u y =>
      change Ledger.Paid T x ([z]++u++[y]) at hp
      have hmid : RankFloor V T (x+[z].sum) u α := by
        intro R hr he v hv
        have hlen := hv.length_le
        have hp' : z::v <+: z::(u++[y]) :=
          (List.prefix_cons_inj z).mpr (List.prefix_append_of_prefix hv)
        have hh := h R hr he (z::v) hp' (by simp) (by simp;omega)
        simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using hh
      exact ((Counted.isolated ht hp.first.first).append (Counted.floor hmid)).append
        (Counted.isolated ht hp.last)

theorem floor_segment (hp : AtCuts G A a b p) (hpay : Ledger.Paid T x p)
    (ht : T.Nonempty) (hij : i ≤ j) (hj : j ≤ p.length)
    (hf : ∀ t, i < t → t < j → ∀ R ⊆ T, rankOn V R = rankOn V T →
      α ≤ levelAt R x p t) :
    OnSegment G A V I T x p a i j α 0 3 := by
  have hs := segment_paid hpay hij
  apply Repairs.unmodified _ (segment_cuts hp hij hj) hs
  apply interior_count ht hs
  intro R hr he u hu h₀ h₁
  rw [segment_level hu]
  rw [segment_length p hj] at h₁
  exact hf _ (by omega) (by omega) R hr he

theorem cheap_segment (hc : CheapAt c) (hm : Market G A V I D a b)
    (hp : AtCuts G A a b p) (hpay : Ledger.Paid T x p) (ht : T.Nonempty)
    (hgap : 0 < gap V T x) (ha : α ≤ gap V T x) (hij : i ≤ j) (hj : j ≤ p.length)
    (hv : travel Finset.univ (segment p i j) ≤ ε) :
    OnSegment G A V I T x p a i j α ε (price c D) := by
  have he := segment_gap hm hp x T i
  have hcuts := segment_cuts hp hij hj
  have h₁ : a+j ≤ b := (Nat.add_le_add_left hj _).trans_eq hp.length
  obtain ⟨q,hq,n,hn,hs⟩ := hc G A V I T (x+(p.take i).sum) (segment p i j)
    (hm.sub (Nat.le_add_right ..) h₁) ht hcuts (segment_paid hpay hij) (he.symm ▸ hgap)
  exact ⟨q,hq,(budget_return hq.2.2.1 _).trans hv,n,hn,hs.reduce (ha.trans_eq he.symm)⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
