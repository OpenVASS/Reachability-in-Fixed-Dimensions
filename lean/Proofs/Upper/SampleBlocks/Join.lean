import Statements.SampleBlocks
import Proofs.Upper.SamplePlan.Theorem

/-! Include the initial charge of a block in its cost. Extend
the weight by zero at the right end. Then a join pays for the
new jump out of the two old endpoint charges. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Grouping

variable {d n k m D H : ℕ} {T R O U : Finset (Fin d)} {V : Space d}
    {x y z : Stock d} {p q u v w : List (Stock d)} {α β δ s M F J : ℝ} {i : Fin d}
    {f : Fin n → Stock d} {ρ : ℕ → Stock d} {a b : ℕ → ℝ}

def joinAt (n : ℕ) (a b : ℕ → ℝ) (t : ℕ) :=
  if t < n then a t else b (t-n)

theorem join_left (a b : ℕ → ℝ) (h : k < m) : joinAt m a b k = a k := if_pos h

theorem join_right (a b : ℕ → ℝ) (n k : ℕ) : joinAt n a b (n+k) = b k := by
  simp [joinAt]

theorem level_left (T : Finset (Fin d)) (x : Stock d) (q : List (Stock d))
    (h : k ≤ p.length) : levelAt T x (p++q) k = levelAt T x p k := by
  rw [levelAt,levelAt,List.take_append_of_le_length h]

theorem level_right (T : Finset (Fin d)) (x : Stock d) (p q : List (Stock d)) (k : ℕ) :
    levelAt T x (p++q) (p.length+k) = levelAt T (x+p.sum) q k := by
  rw [levelAt,levelAt,List.take_length_add_append,List.sum_append,add_assoc]

theorem level_end (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) :
    levelAt T x p p.length = mass T (x+p.sum) := by simp [levelAt]

noncomputable def chargeAt (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d))
    (a : ℕ → ℝ) := a 0 * mass T x + toll T x p a

theorem toll_join (T : Finset (Fin d)) (x : Stock d) (p q : List (Stock d))
    (a b : ℕ → ℝ) :
    toll T x (p++q) (joinAt p.length a b) =
      toll T x p (joinAt p.length a b) + toll T (x+p.sum) q b := by
  rw [toll,List.length_append,Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun t ht => by
      rw [level_left _ _ _ (Finset.mem_range.mp ht)]
  · exact Finset.sum_congr rfl fun t _ => by
      rw [add_assoc,join_right,join_right,level_right]

theorem charge_join (hp : Ledger.Paid T x p) (ha : a p.length = 0) (hb : 0 ≤ b 0)
    (q : List (Stock d)) :
    chargeAt T x (p++q) (joinAt p.length a b) ≤
      chargeAt T x p a + chargeAt T (x+p.sum) q b := by
  unfold chargeAt
  rw [toll_join]
  cases h : p.length with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero h
    subst p
    change a 0 = 0 at ha
    simp [joinAt, toll, ha]
  | succ r =>
    rw [join_left _ _ (Nat.succ_pos _)]
    have ht : toll T x p (joinAt (r+1) a b) ≤ toll T x p a + b 0 * mass T (x+p.sum) := by
      unfold toll
      rw [h, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      apply add_le_add
      · exact le_of_eq (Finset.sum_congr rfl fun t ht => by
          have := Finset.mem_range.mp ht
          rw [join_left _ _ (by omega : t < r+1), join_left _ _ (by omega : t+1 < r+1)])
      · rw [join_left _ _ (Nat.lt_succ_self _),show joinAt (r+1) a b (r+1) = b 0 by simp [joinAt],
          ← h, ha, sub_zero,level_end,← add_mul]
        apply mul_le_mul_of_nonneg_right _ (mass_nonneg fun _ hi => hp.finish hi)
        simpa only [abs_of_nonneg hb] using abs_sub (a r) (b 0)
    linarith only [ht]

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
