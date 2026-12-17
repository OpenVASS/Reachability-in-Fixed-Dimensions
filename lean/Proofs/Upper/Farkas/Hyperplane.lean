import Proofs.Upper.Farkas.Bound
import Proofs.Upper.Eliminate.Exact

/-! A weak price on the whole graph gives prescribed affine levels
in a product of elementary size. The row need not have one sign on
the individual counters. All witness cutoff answers are preserved. -/

namespace VASS.Ordinary

open Bounds

namespace Price

def consumption (c s : ℕ) := s*(elementary c s * 2^s)
def allowance (c s : ℕ) := consumption c s + s*consumption c s

theorem allowance_elementary (c : ℕ) : Within family (allowance c) := by
  have h := basic
  have he : Within family (consumption c) :=
    h.mul ((h.elementary c).mul ((Within.const 2).pow h))
  exact he.add (h.mul he)

theorem product_uniform (c : ℕ) :
    ∃ b, ∀ s B m, B ≤ allowance c s → m ≤ s →
      (2*B+1)*(s+2*(m+1)*(B.size+1)) ≤ elementary b s := by
  have h := basic
  have e := allowance_elementary c
  obtain ⟨b,hb⟩ := (((Within.const 2).mul e).add (.const 1)).mul
    (h.add (((Within.const 2).mul (h.add (.const 1))).mul (e.add (.const 1))))
  refine ⟨b,fun s B m he hm => ?_⟩
  have h₀ : B.size ≤ allowance c s := (Nat.size_le.mpr (pow_two_ge B)).trans he
  exact (Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left _ he))
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hm))
      (Nat.succ_le_succ h₀)) _)).trans (hb _)

end Price

theorem price_reduction : PriceReduction := by
  obtain ⟨c,hc⟩ := Priced.small
  obtain ⟨b,hb⟩ := Price.product_uniform c
  refine ⟨b,?_⟩
  intro d A h
  obtain ⟨f,hf,hn,he⟩ := hc A h
  let M := Price.consumption c A.size
  have hm (a) (ha : a ∈ A.graph) : (pairing f a.change).natAbs ≤ M :=
    (pairing_bound he (fun i => (A.change_lt ha i).le)).trans (Nat.mul_le_mul_right _ A.width_le)
  have hp (x : Config d) (hx : x.size ≤ A.size) :
      (Linear.read f x.stock).natAbs ≤ M := by
    apply le_trans (Linear.read_bound (N := 2^A.size) he (fun j => (A.endpoint_lt hx j).le))
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ A.width_le
  have hs : Store.capacity A f M ≤ Price.allowance c A.size :=
    Nat.add_le_add (max_le (hp _ A.source_le) (hp _ A.target_le))
      (Nat.mul_le_mul_right _ A.count_le)
  obtain ⟨hr,hw,_,hl,hz⟩ := Store.whole_product A f M hn hm
  exact ⟨_,⟨f,hf,hz⟩,hl.trans (hb _ _ _ hs A.count_le),hr,hw⟩

end VASS.Ordinary
