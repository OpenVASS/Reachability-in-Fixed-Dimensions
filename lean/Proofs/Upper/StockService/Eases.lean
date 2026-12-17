import Proofs.Upper.StockService.Split

/-! Spend one request per piece of the omitted-test partition. Both cuts can lie
inside a visit. The original total determines the next entering stock. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

open Scales

theorem serve_eases {A R B : ℕ → ℕ} {n : ℕ}
    (ho : OfferedList G C a b m) (hp : Ledger.Paid T x m) (he : Ledger.Eases T x m n)
    (ha : Monotone A) (hr : Monotone R) (hb : Monotone B)
    (piece : ∀ i j D y u, a ≤ i → i ≤ j → j ≤ b → D ⊂ T → u ≠ [] → u ⊆ m →
      OfferedList G C i j u → Ledger.FreeOrder (T \ D) y u → Ledger.Paid D y u →
      Request d p q k (fun w z => Service G C D y i j (A w) (R z) (B w) u)) :
    Request d p q (n*k) (fun w z => Service G C T x a b (A w) (R z) (n*B w) m) := by
  induction he generalizing a with
  | nil =>
    cases ho with
    | nil hab =>
      apply fixed (Service.nil hab (fun i hi => hp.start hi))
      exact Service.shrinks ha hr (fun _ _ h => Nat.mul_le_mul_left _ (hb h))
  | @cons x u v n D hu hd hf ht _ ih =>
    obtain ⟨i,hi,hb',hu',hv'⟩ := offered_split ho
    have h₁ := piece a i D x u le_rfl hi hb' hd hu (List.prefix_append _ _).subset hu' hf ht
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
