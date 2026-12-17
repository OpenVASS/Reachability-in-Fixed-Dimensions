import Proofs.Upper.DonorPrefix.Partition

/-! Independent partitions use one common suffix. All prefix
bounds use the initial word, including its original test floor. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}

namespace Plain

open Alphabet

variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}
variable {E : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d}

open Greedy
open Reservation (units units_le units_bound units_nonneg units_add scene_mono)

variable {Ω Ω' : Finset (Mark d P)}

theorem first_floor (hf : Ledger.Floor T x (p++q) α) : Ledger.Floor T x p α :=
  fun _ hu => hf _ (hu.trans (List.prefix_append _ _))

theorem first_travel (h : travel T (p++q) ≤ α) : travel T p ≤ α := by
  rw [travel_append] at h
  exact (le_add_of_nonneg_right (travel_nonneg ..)).trans h

theorem last_travel (h : travel T (p++q) ≤ α) : travel T q ≤ α := by
  rw [travel_append] at h
  exact (le_add_of_nonneg_left (travel_nonneg ..)).trans h

theorem requests (ih : Joint e c j) (sc : Scene G A H L)
    (hV : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*j+1)
    (ht : T.Nonempty) (hx : x-y ∈ silentSpace H A.waiting)
    (hu : Visits G A a b cs) (hv : Visits G A i l ds)
    (ho : Uses (mark (silentSpace H A.waiting) y) Ω cs)
    (hr : Greedy.Full (mark (silentSpace H A.waiting) y) Ω ds)
    (hp : Ledger.Paid T x (moves cs)) (hα : 0 ≤ α) (hf : Ledger.Floor T x (moves cs) α)
    (hm : travel T (moves cs) ≤ (B : ℝ)*α)
    (hP : P ≤ L) (hN : N ≤ L) (hX : selectionCost e 3 1 L ≤ X) :
    ∃ n ≤ cs.length*(2*T.card*B+1),
      PlanFor G A T x a b (moves cs) ds (units N n) c j (n*X) X h := by
  induction hu generalizing x with
  | nil => exact ⟨0,Nat.zero_le _,.empty hv le_rfl hp (units_nonneg ..)⟩
  | @cons F b cs hF _ recu =>
    rw [moves_cons] at hp hf hm
    obtain ⟨E,he,heq⟩ := hr _ (ho F List.mem_cons_self)
    obtain ⟨n,hn,hease⟩ := Ledger.omit_tests.1 T x _ α B ht hα hp.first
      (first_floor hf) (first_travel hm)
    have h₁ := fragments (h := h) ih sc hV hd hx hF hv he heq le_rfl le_rfl hF.source
      (budget_iff.mpr le_rfl) hp.first hease hP hN hX
    obtain ⟨m,hk,h₂⟩ := recu (advance sc hF.source hx)
      (fun _ hi => ho _ (List.mem_cons_of_mem _ hi)) hp.last hf.last (last_travel hm)
    refine ⟨n+m,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm n m]
      exact Nat.add_le_add hk hn
    rw [moves_cons,units_add,Nat.add_mul]
    exact h₁.append h₂ (Nat.le_succ _) (units_nonneg ..) (units_nonneg ..)

theorem donor_prefix : DonorPrefix := by
  intro d P a b L e c j w N X h G A H T x y cs F ds Ω α ih sc V hV hd ht hP hx hu hv ho
    hr hp hα hf hm hn hl hcap hX hraise
  have hL := Nat.le_add_right L N
  obtain ⟨n,hn',hs⟩ := requests (h := h) ih (scene_mono sc hL) (hV.mono hL)
    hd ht hx hu hv ho hr hp.first hα hf hm (hP.trans hL) (Nat.le_add_left _ _) hX
  have hN := hn'.trans hn
  exact (hs.relax le_rfl (Nat.mul_le_mul_right _ hN) le_rfl le_rfl).finish hl hcap
    hv hraise (units_nonneg ..) (units_le (hN.trans (Nat.le_succ _))) hp

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
