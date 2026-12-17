import Proofs.Upper.PriceRecursion.Base

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

abbrev Task := ℕ → (ℕ → ℕ) → Prop

def expanded (a N n : ℕ) := (elementary a)^[N^n]

def Layer (d a N n : ℕ) (P : Task) :=
  ∀ q, d ≤ q → (elementary a)^[n] q ≤ N → P q (expanded a N n)

def Raises (P : Task) := ∀ {q f g}, P q f → (∀ x, f x ≤ g x) → P q g

def From (d b : ℕ) (P Q : Task) :=
  ∀ q, d ≤ q → ∀ f, Enough b f → P (elementary b q) f → Q q (f^[elementary b q])

theorem Layer.step {P Q : Task} (h : Layer d a N n P) (he : From d b P Q)
    (hm : Raises Q) (hb : b ≤ a) (hN : 1 ≤ N) : Layer d a N (n+1) Q := by
  intro q hd hs
  rw [iterate_succ_apply] at hs
  have hf : Enough a (elementary a) := ⟨elementary_mono a,fun _ => le_rfl⟩
  have hr := Budget.elementary_index hb q
  have hq := (Nat.le_add_right q b).trans (elementary_ge b q)
  have hi := h (elementary b q) (hd.trans hq)
    ((iterate_nat_mono hf.mono n hr).trans hs)
  have hn := hr.trans ((iterate_nat_le hf.ge (Nat.zero_le n) (elementary a q)).trans hs)
  have hf' : Enough a (expanded a N n) := hf.iterated (one_le_pow₀ hN)
  refine hm (he q hd _ (hf'.smaller hb) hi) ?_
  intro x
  unfold expanded
  rw [pow_succ,iterate_mul]
  exact iterate_nat_le hf'.ge hn x

theorem layers (hp : PriceStep) (hs : ShortStep) :
    ∃ a, ∀ d k N, 1 ≤ N → Layer d a N (2*k+1) (PriceAt d k) := by
  obtain ⟨a₀,h₀⟩ := zero_bound
  obtain ⟨a₁,h₁⟩ := hp
  obtain ⟨a₂,h₂⟩ := hs
  let a := a₀+a₁+a₂
  refine ⟨a,?_⟩
  intro d k N hn
  have hprice (j) : From d a₁ (ShortAt d j) (PriceAt d j) := h₁ d j
  have hshort (j) : From d a₂ (PriceAt d j) (ShortAt d (j+1)) := h₂ d j
  have hpr (j) : Raises (PriceAt d j) := fun h => PriceAt.raise h
  have hsh (j) : Raises (ShortAt d j) := fun h => ShortAt.raise h
  have h₀' : Layer d a N 0 (ShortAt d 0) := by
    intro q _ _
    rw [expanded,pow_zero,iterate_one]
    exact ShortAt.raise (h₀ d q) (Budget.elementary_index (by unfold a; omega))
  have h (j) : Layer d a N (2*j) (ShortAt d j) := by
    induction j with
    | zero => exact h₀'
    | succ j ih =>
      rw [Nat.mul_succ]
      exact (ih.step (hprice j) (hpr j) (by unfold a; omega) hn).step
        (hshort j) (hsh _) (by unfold a; omega) hn
  exact (h k).step (hprice k) (hpr k) (by unfold a; omega) hn

end CI

end VASS.Ordinary.Travel.Pricing
