import Proofs.Upper.LinearMargin.Fee

namespace VASS.Ordinary.Raw.Interior

open Chain Reversible Rounding Linear

variable {d k b m q D M L N B R H U Z : ℕ} {J : Journey d} {G : List (Arc d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {p : Raw.Price d} {P : Sheet d} {x y : Stocking d}

def cap (k D : ℕ) := (D+k*k)*expansion k + low k*k

theorem increase (hq : 0 < q) (hd : distance J ≤ q*D)
    (hz : Z ≤ k) (hn : N ≤ (distance J + k*k)*expansion k) :
    N + q*low k*Z ≤ q*cap k D := by
  rw [cap,mul_add,← mul_assoc,← mul_assoc]
  exact Nat.add_le_add (hn.trans (Nat.mul_le_mul_right _ (by
    rw [mul_add]
    exact Nat.add_le_add hd (Nat.le_mul_of_pos_left _ hq)))) (Nat.mul_le_mul_left _ hz)

theorem alternative (s : Schedule J k b) (hd : d ≤ k)
    {n : Fin s.count → ℕ} (hn : Balance s.cycles s.path J.start J.finish n)
    (hL : 0 < L) (hl : J.graph.length ≤ L) (hv : BoundUpdates J.graph L) (hk : L ≤ k)
    (hw : Run J.graph J.start J.word J.finish) (hz : marginSize d s.count (L*L) ≤ k)
    (hq : 0 < q) :
    (∃ r, Balance s.cycles s.path J.start J.finish r ∧
      (∀ i, q*low k ≤ r i) ∧
      ∀ i, r i ≤ (distance J + k*k)*expansion k + q*low k*marginSize d s.count (L*L)) ∨
    ∃ p : Raw.Price d, p.Proper J.graph ∧ p.Small (priceBound k) ∧
      p.total J.start J.finish ≤ q * feeRate k := by
  obtain ⟨u,hu,hb⟩ := start_counts s hd hn hL hl hv hk
  have ht := margin_alternative _ _ (q*low k) u (fits_values s.catalogue hl hv)
  simp only [Fintype.card_fin] at ht
  rcases ht with ⟨m,hm,he⟩ | ⟨f,hf,hg,hi,hc⟩
  · refine .inl ⟨m,fun j => ?_,fun i => (he i).1,
      fun i => (he i).2.1.trans (Nat.add_le_add_right (hb i) _)⟩
    rw [← read_values,hm,read_values]
    exact hu j
  · exact .inr (fee s hd hw hu (f := f) (fun j => (hf j).trans hz) hg hi hc hz hq)

def denom (k H : ℕ) := 2*H*feeRate k + 1

def depth (k H : ℕ) := k + cap k (denom k H)*k

def quantity (k b H N : ℕ) := minimum b + N / denom k H

theorem cover : N ≤ quantity k b H N * denom k H := by
  have h : 0 < denom k H := Nat.succ_pos _
  apply le_trans ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (N / denom k H))).le
  apply Nat.mul_le_mul_right
  unfold quantity minimum
  omega

theorem split (ht : M ≤ quantity k b H N * feeRate k) :
    M ≤ 2 * minimum b * feeRate k ∨ H * M ≤ N := by
  by_cases h : M ≤ 2 * minimum b * feeRate k
  · exact .inl h
  unfold quantity at ht
  rw [add_mul] at ht
  rw [mul_assoc] at h
  right
  have h₁ : M ≤ 2*((N / denom k H)*feeRate k) := by omega
  apply le_trans (Nat.mul_le_mul_left H h₁)
  rw [show H*(2*((N / denom k H)*feeRate k)) =
    (N / denom k H)*(2*H*feeRate k) by ring]
  exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.div_mul_le_self _ _)

end VASS.Ordinary.Raw.Interior
