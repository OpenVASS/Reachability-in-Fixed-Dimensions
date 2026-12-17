import Proofs.Upper.RankEases.Transfer

/-! A replacement may leave an unpaid suffix. At every prefix of the
replacement the omitted stocks still cover the variation of that suffix,
in addition to the prescribed reserve. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {K : Space d} {W : Finset (Fin d)} {L n m k F : ℕ} {A : ℝ}


namespace SpareEases

variable {t : ℕ}

theorem surplus (ho : ∀ i ∈ T \ R, t * travel T p ≤ x i)
    (he : Preserves p (u++v)) (hi : i ∈ T \ R) :
    ((t : ℝ)-1)*travel T p + expense v i ≤ x i + u.sum i := by
  have hb := (he.2 i).trans (le_travel (Finset.mem_sdiff.mp hi).1 p)
  rw [expense_append,Pi.add_apply] at hb
  linarith only [ho i hi,hb,(abs_le.mp (abs_sum u i)).1]

theorem prefix_surplus (ho : ∀ i ∈ T \ R, t * travel T p ≤ x i)
    (he : Preserves p (q++r)) (hu : u <+: q) (hi : i ∈ T \ R) :
    ((t : ℝ)-1)*travel T p + expense r i ≤ x i + u.sum i := by
  obtain ⟨v,rfl⟩ := hu
  rw [List.append_assoc] at he
  have hb := surplus ho he hi
  rw [expense_append,Pi.add_apply] at hb
  exact (add_le_add le_rfl (le_add_of_nonneg_left (expense_nonneg v i))).trans hb

theorem buffered (hs : Sufficient K D R) (hy : y ∈ K)
    (hm : ∀ z ∈ q, z ∈ K) (ho : ∀ i ∈ T \ R, t * travel T p ≤ x i)
    (he : Preserves p (q++r)) (hp : Ledger.Paid D y q)
    (hb : ∀ i ∈ T \ R, x i - y i ≤ ((t : ℝ)-1)*travel T p) :
    Ledger.Paid T y q ∧ ∀ u, u <+: q → y+u.sum ∈ K ∧
      ∀ i ∈ T \ R, expense r i ≤ y i + u.sum i := by
  have hu (u) (h : u <+: q) (i) (hi : i ∈ T \ R) : expense r i ≤ y i + u.sum i := by
    linarith only [prefix_surplus ho he h hi,hb i hi]
  refine ⟨?_,fun u h => ⟨RankEases.cut_mem hy hm h,hu u h⟩⟩
  intro u h i hi
  by_cases hr : i ∈ R
  · exact hs.paid hy hm hp _ h _ hr
  exact (expense_nonneg r i).trans (hu u h _ (Finset.mem_sdiff.mpr ⟨hi,hr⟩))

end SpareEases
end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

open Redemption Scales

theorem serve_spare_eases {t : ℕ} {K : Space d} {A R B : ℕ → ℕ} {n : ℕ}
    (ho : OfferedList G C a b m) (hp : Ledger.Paid T x m) (he : SpareEases K T t x m n)
    (ha : Monotone A) (hr : Monotone R) (hb : Monotone B)
    (piece : ∀ i j D y u, a ≤ i → i ≤ j → j ≤ b → D ⊂ T → u ≠ [] → u ⊆ m →
      OfferedList G C i j u → Ledger.FreeOrder (T \ D) y u → Ledger.Paid D y u →
      rankOn K D < rankOn K T → y ∈ K → (∀ z ∈ u, z ∈ K) →
      (∀ v, v <+: u → y+v.sum ∈ K) →
      ((u.length = 1 ∧ D = ∅) ∨ ((∀ i ∈ T \ D, t * Ledger.travel T u ≤ y i) ∧
        (∀ i ∈ D, y i < t * Ledger.travel T u))) →
      Request d p q k (fun w z => Service G C D y i j (A w) (R z) (B w) u)) :
    Request d p q (n*k) (fun w z => Service G C T x a b (A w) (R z) (n*B w) m) := by
  induction he generalizing a with
  | nil =>
    cases ho with
    | nil hab =>
      apply fixed (Service.nil hab (fun i hi => hp.start hi))
      exact Service.shrinks ha hr (fun _ _ h => Nat.mul_le_mul_left _ (hb h))
  | @cons x u v n D hu hd hD hx hm hf hs ht _ ih =>
    obtain ⟨i,hi,hb',hu',hv'⟩ := offered_split ho
    have h₁ := piece a i D x u le_rfl hi hb' hd hu (List.prefix_append _ _).subset hu' hf ht
      hD hx hm (fun _ hv => RankEases.cut_mem hx hm hv) hs
    have h₂ := ih hv' hp.last (by
      intro l r E y z h₁ h₂ h₃ h₄ h₅ h₆
      exact piece l r E y z (hi.trans h₁) h₂ h₃ h₄ h₅
        (h₆.trans (List.suffix_append _ _).subset))
    rw [Nat.succ_mul,Nat.add_comm]
    apply (h₁.pair h₂ (Service.shrinks ha hr hb)).map le_rfl
    intro w z h
    rw [Nat.succ_mul,Nat.add_comm]
    exact (h.1.restore hf).append h.2

end VASS.Ordinary.Raw.Terminal.Outer
