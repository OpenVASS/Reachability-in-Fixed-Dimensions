import Proofs.Upper.ReservedTests.Visit

/-! One test per visit. The number of visits enters the bound
on sites, yet the entire calculation at this level still has a
fixed level-three cost. -/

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
variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

namespace Reservation

theorem Choice.cons
    (h₁ : (Z.part (units L 1)).Choice G A V T x a i p c j μ R₀ k 1)
    (h₂ : (Z.part (units L n)).Choice G A V T (x+p.sum) l b q c j μ R₀ (n*k) n)
    (hM : Monotone μ) (hR : Monotone R₀) (hi : i ≤ l) :
    (Z.part (units L (n+1))).Choice G A V T x a b (p++q) c j μ R₀ ((n+1)*k) (n+1) := by
  rw [Nat.add_comm n 1,units_add,Nat.add_mul,one_mul]
  exact h₁.append h₂ hM hR (units_nonneg ..) (units_nonneg ..) hi

theorem short (hr : 3 ≤ r) (ih : Inherited e c (r-1)) (sc : Scene G A H L)
    (hs : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (ht : Test d L P e μ) (hab : a ≤ b) (hv : Visits G A a (b+1) cs)
    (hp : Ledger.Paid T x (moves cs))
    (hz : Z.Ready G A (silentSpace H A.waiting) T x a b (moves cs) L)
    (hR : Monotone R₀) :
    (Z.part (units L cs.length)).Choice G A (silentSpace H A.waiting) T x a b
      (moves cs) c (r-1) μ R₀ cs.length cs.length := by
  induction cs generalizing a x with
  | nil => cases hv;omega
  | cons F cs hyp =>
    obtain ⟨rfl,hf,hw⟩ := hv.bounds
    rw [moves_cons] at hp hz ⊢
    by_cases hn : cs = []
    · subst cs
      have hb := Alphabet.end_eq hw (.nil _)
      have : b = F.last := by omega
      subst b
      simp only [moves_nil,List.append_nil,List.length_singleton] at hp hz ⊢
      exact one_visit hr ih sc hs hd ht hf hp hz
    have h := hw.nonnil hn
    have hle := hf.order
    have hv' := hw.source h
    rw [Nat.add_sub_cancel] at hv'
    have h₁ := hz.left (by omega : F.last ≤ b) (hv'.sub (by omega) le_rfl)
    have h₂ := hz.right (by omega : F.first ≤ F.last+1) (hf.source.sub le_rfl (by omega))
      (Alphabet.sum_mem_space (silent_offers sc.space hf.source))
    have hu := one_visit (R₀ := R₀) hr ih sc hs hd ht hf hp.first h₁
    have hv := hyp (by omega) hw hp.last h₂
    simpa only [List.length_cons,mul_one] using
      (hu.cons (by rw [mul_one];exact hv) ht.increasing hR (Nat.le_succ _) (n := cs.length))

theorem short_word : ShortWord := by
  intro e
  obtain ⟨f,hf,ht⟩ := test_size e
  refine ⟨f+1,?_⟩
  intro d L a b c r P G A H Z T x cs R hr ih sc V hs hd hP hab hv hn hp hz hR
  have h := short hr ih sc hs hd (ht _ _ _ sc.dim hP) hab hv hp hz hR
  apply (h.widen hz (units_nonneg ..) (units_le hn)).relax le_rfl
    (fun _ => price.mono (Nat.le_succ _) le_rfl)
  intro B
  rw [one_mul]
  exact price.mul (hn.trans ((show L+1 ≤ L+B+f by omega).trans (selectionCost.ge ..))) le_rfl

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
