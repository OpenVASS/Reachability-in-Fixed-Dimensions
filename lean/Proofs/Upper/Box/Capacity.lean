import Proofs.Upper.Box.Weights
import Proofs.Upper.Graph.Prices
import Proofs.Complexity.Bounds

/-! A bounded coordinate at every cut of every accepting run.
The elementary capacity is a function of the instance size alone. -/

namespace VASS.Ordinary

variable {d : ℕ} {i : Fin d} {A : Instance d}

theorem signed_abs (neg : Bool) (f : Fin d → ℕ) (i : Fin d) :
    (signed neg f i).natAbs = f i := by cases neg <;> simp [signed]

theorem signed_read (neg : Bool) (f x : Fin d → ℕ) :
    (Linear.read (signed neg f) x).natAbs = ∑ j, f j*x j := by
  have he : Linear.read (signed neg f) x =
      if neg then -((∑ j, f j*x j : ℕ) : ℤ) else ((∑ j, f j*x j : ℕ) : ℤ) := by
    cases neg <;> simp [Linear.read,signed,Finset.sum_neg_distrib]
  rw [he]
  split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast]

theorem stock_le_signed (neg : Bool) {f : Fin d → ℕ} (hi : 0 < f i) (x : Fin d → ℕ) :
    x i ≤ (Linear.read (signed neg f) x).natAbs := by
  rw [signed_read]
  exact (Nat.le_mul_of_pos_left _ hi).trans (Finset.single_le_sum (f := fun j => f j*x j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem pairing_bound {f v : Row d} {M N : ℕ}
    (hf : ∀ j, (f j).natAbs ≤ M) (hv : ∀ j, (v j).natAbs ≤ N) :
    (pairing f v).natAbs ≤ d * (M*N) := by
  have he := Linear.sum_abs_le (M := M*N) (fun j => f j * v j) Finset.univ
    (fun j => by rw [Int.natAbs_mul];exact Nat.mul_le_mul (hf j) (hv j))
  simpa only [Finset.card_univ,Fintype.card_fin] using he

namespace Price

def entry (s : ℕ) := s * (weight s * 2^s)
def cap (s : ℕ) := entry s + s * entry s

open Bounds

abbrev family := prev (k := 3) le_rfl

theorem basic : Within family (fun s => s) := ⟨0,fun _ => le_rfl⟩

theorem cap_elementary : Within family cap := by
  have hs := basic
  have hn : Within family count := (hs.add (.const 1)).pow hs
  have hm := (Within.const 2).pow hs
  have hw : Within family weight :=
    (((Within.const 2).mul (((hs.add hn).add (.const 1)).mul
      ((hs.mul hm).add (.const 1)))).add (.const 1)).pow hn
  have he : Within family entry := hs.mul (hw.mul hm)
  exact he.add (hs.mul he)

end Price

theorem Controlled.cap {w u v : List (Arc d)} {y : Config d} (h : Controlled A.graph i)
    (hw : Run A.graph A.source w A.target) (e : w = u ++ v) (hu : Run A.graph A.source u y) :
    y.stock i ≤ Price.cap A.size := by
  obtain ⟨neg,f,hp,hn,hb⟩ := Controlled.small (A := A) h
  have hf (j) : (signed neg f j).natAbs ≤ Price.weight A.size := by
    rw [signed_abs]
    exact hb j
  have hc : ∀ a ∈ A.graph, (pairing (signed neg f) a.change).natAbs ≤ Price.entry A.size :=
    fun _ ha => (pairing_bound hf (fun j => (A.change_lt ha j).le)).trans
      (Nat.mul_le_mul_right _ A.width_le)
  have he (x : Config d) (hx : x.size ≤ A.size) :
      (Linear.read (signed neg f) x.stock).natAbs ≤ Price.entry A.size := by
    apply le_trans (Linear.read_bound (N := 2^A.size) hf (fun j => (A.endpoint_lt hx j).le))
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ A.width_le
  exact (stock_le_signed neg hp y.stock).trans ((hn.box hw hc u v y e hu).trans
    (Nat.add_le_add (max_le (he _ A.source_le) (he _ A.target_le))
      (Nat.mul_le_mul_right _ A.count_le)))

theorem coordinate_bound : CoordinateBound := by
  obtain ⟨c,hc⟩ := Price.cap_elementary
  exact ⟨c,fun A _ h _ hw _ _ _ e hu => (Controlled.cap (A := A) h hw e hu).trans (hc _)⟩

end VASS.Ordinary
