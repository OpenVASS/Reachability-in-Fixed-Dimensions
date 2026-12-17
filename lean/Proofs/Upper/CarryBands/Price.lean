import Statements.ScanPrice
import Proofs.Upper.CarryBands.Theorem

/-! First fix the cost of all simultaneous scans from the entry size.
A later elementary enlargement only changes its uniform constant. -/

namespace VASS.Ordinary.Raw.Terminal

open Budget Bounds Function

theorem ScanResult.mono {I : Type} {d j X N K : ℕ} {Z : I → ScanTask d}
    (h : ScanResult Z j X N) (hk : N ≤ K) : ScanResult Z j X K := by
  rcases h with ⟨i,hi⟩ | ⟨M,hm,he,hs⟩
  · exact .inl ⟨i,hi.enlarge hk⟩
  exact .inr ⟨M,hm,he.trans hk,fun i =>
    ((hs i).relax le_rfl le_rfl le_rfl hk).enlarge hk⟩

theorem scanPrice.ge (a j n X : ℕ) : n+X ≤ scanPrice a j n X := grow ..

theorem scanPrice.after (a b : ℕ) : ∃ c, ∀ j n X, 2 ≤ j →
    elementary b (scanPrice a j n X) ≤ scanPrice c j n X := by
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := (Within.const (b+2)).add ((Within.const b).add (e.elementary a))
  refine ⟨c,?_⟩
  intro j n X hj
  let Y := scanPrice a j n X
  have hy := iter_grows (F_ge j) b Y
  have hb : b ≤ (F j)^[b] Y := by omega
  have hz : Y ≤ (F j)^[b] Y := grow ..
  apply (plain_paid hj hb le_rfl hz le_rfl).trans
  unfold Y scanPrice
  rw [← iterate_add_apply,← iterate_add_apply,Nat.add_assoc (b+2) b]
  exact iterate_nat_le (le_F j) (hc n) _

theorem priced_bands : PricedBands := by
  obtain ⟨a,ha⟩ := carry_bands
  obtain ⟨v,hv⟩ := batch_length
  have e := elementary_start (id : ℕ → ℕ)
  have hk := ((Within.const 2).mul e).add (.const 1)
  obtain ⟨b,hb⟩ := (((Within.const a).mul hk).mul ((e.add e).elementary v)).add (.const a)
  refine ⟨b,?_⟩
  intro I fi d Z X n j hd hn hi hj hz hs
  have hl := (hv d _ n hi).trans (elementary_mono v (Nat.add_le_add_right hn n))
  apply (ha Z X _ j (2*n+1) hd hl hj (by omega) hz hs).mono
  apply le_trans _ (iterate_nat_le (le_F j) (hb n) (n+X))
  change (F j)^[a*(2*n+1)*elementary v (n+n)] (X+a) ≤
    (F j)^[a*(2*n+1)*elementary v (n+n)+a] (n+X)
  rw [iterate_add_apply]
  apply iterate_nat_mono (F_mono j)
  have := iter_grows (F_ge j) a (n+X)
  omega

theorem cutoff_two {c j x : ℕ} (hj : 3 ≤ j) (hx : c+2 ≤ x) :
    cutoff j c x ≤ twoCalls j x := by
  have h : elementary c x ≤ (F 2)^[c+2] x :=
    plain_paid le_rfl (by omega : c ≤ x) le_rfl le_rfl le_rfl
  have he : elementary c x ≤ F 3 x :=
    h.trans (iterate_nat_le (le_F 2) (by omega : c+2 ≤ x+1) x)
  exact F_mono j (he.trans (F_index hj x))

end VASS.Ordinary.Raw.Terminal
