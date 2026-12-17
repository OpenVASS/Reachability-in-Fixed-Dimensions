import Proofs.Upper.RankEases.Basic
import Proofs.Upper.PlanarTests.Transfer
import Proofs.Upper.StockService.Split

/-! Safety of a replacement can be checked using a sufficient set of
retained tests. On an omitted coordinate a change of entrance can pay
for a corresponding increase of the total debit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {K : Space d} {W : Finset (Fin d)} {L n m k F : ℕ} {A : ℝ}


namespace RankEases

theorem transfer (hs : Sufficient K D R) (hy : y ∈ K)
    (hq : ∀ z ∈ q, z ∈ K) (hf : FreeOrder (T \ R) x p)
    (hv : ∀ i ∈ T \ R, expense q i - q.sum i - (expense p i - p.sum i) ≤ 2*(y i - x i))
    (hp : Ledger.Paid D y q) :
    Ledger.Paid T y q ∧ ∀ u, u <+: q → y+u.sum ∈ K := by
  have he : FreeOrder (T \ R) y q := by
    intro i hi
    linarith only [hf i hi,hv i hi]
  exact ⟨he.restore (Preserves.refl _) (hs.paid hy hq hp),fun _ hu => cut_mem hy hq hu⟩

theorem restore (hs : Sufficient K D R) (hx : x ∈ K)
    (hq : ∀ z ∈ q, z ∈ K) (hf : FreeOrder (T \ R) x p)
    (he : Preserves p q) (hp : Ledger.Paid D x q) :
    Ledger.Paid T x q ∧ ∀ u, u <+: q → x+u.sum ∈ K :=
  ⟨hf.restore he (hs.paid hx hq hp),fun _ hu => cut_mem hx hq hu⟩

end RankEases
end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

open Redemption Scales

theorem serve_rank_eases {K : Space d} {A R B : ℕ → ℕ} {n : ℕ}
    (ho : OfferedList G C a b m) (hp : Ledger.Paid T x m) (he : RankEases K T x m n)
    (ha : Monotone A) (hr : Monotone R) (hb : Monotone B)
    (piece : ∀ i j D y u, a ≤ i → i ≤ j → j ≤ b → D ⊂ T → u ≠ [] → u ⊆ m →
      OfferedList G C i j u → Ledger.FreeOrder (T \ D) y u → Ledger.Paid D y u →
      rankOn K D < rankOn K T → y ∈ K → (∀ z ∈ u, z ∈ K) →
      (∀ v, v <+: u → y+v.sum ∈ K) →
      Request d p q k (fun w z => Service G C D y i j (A w) (R z) (B w) u)) :
    Request d p q (n*k) (fun w z => Service G C T x a b (A w) (R z) (n*B w) m) := by
  induction he generalizing a with
  | nil =>
    cases ho with
    | nil hab =>
      apply fixed (Service.nil hab (fun i hi => hp.start hi))
      exact Service.shrinks ha hr (fun _ _ h => Nat.mul_le_mul_left _ (hb h))
  | @cons x u v n D hu hd hD hx hm hf ht _ ih =>
    obtain ⟨i,hi,hb',hu',hv'⟩ := offered_split ho
    have h₁ := piece a i D x u le_rfl hi hb' hd hu (List.prefix_append _ _).subset hu' hf ht
      hD hx hm (fun _ hv => RankEases.cut_mem hx hm hv)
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
