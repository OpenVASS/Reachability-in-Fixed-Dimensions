import Proofs.Upper.ConstantPrice.Pull

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k : ℕ} {I J K O : Type}
  {S : Setup} {t : K → Term d I J} {F U : K → Frame I}
  {c : K → Finset O} {T : K → O → I → ℤ} {ρ q : O → ℝ} {x : K → ℝ}
  {θ b : ℝ} {a : K} {w : List (Arc d)}

variable [Fintype I] {t' : Term d I J} {f v : I → ℤ} {W : O → I → ℤ}

theorem dot_bound (hn : Fintype.card I ≤ p) (hf : ∀ i, (f i).natAbs ≤ B)
    (hv : ∀ i, (v i).natAbs ≤ L) : (dot f v).natAbs ≤ p*(B*L) := by
  have he : |dot f v| ≤ ((p*(B*L):ℕ):ℤ) := calc
    _ ≤ ∑ i, |f i * v i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : I, ((B*L:ℕ):ℤ) := sum_le_sum fun i _ => by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (show (f i * v i).natAbs ≤ B*L from by
        rw [Int.natAbs_mul];exact Nat.mul_le_mul (hf i) (hv i))
    _ ≤ _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; exact_mod_cast Nat.mul_le_mul_right (B*L) hn
  rwa [← Int.natCast_natAbs,Int.ofNat_le] at he

def through (t : Term d I J) (W : O → I → ℤ) (i : O) (e : Arc d) :=
  dot (W i) (fun j => t.map j e)

theorem through_read (t : Term d I J) (W : O → I → ℤ) (w : List (Arc d)) (i : O) :
    reading (through t W i) w = applyInt W (t.vector w) i := by
  induction w with
  | nil => simp [applyInt,dot,Term.vector]
  | cons e w ih =>
    rw [reading_cons,ih]
    simp only [through,applyInt,dot,Term.vector,reading_cons,mul_add,sum_add_distrib]

theorem through_real (t : Term d I J) (W : O → I → ℤ) (w : List (Arc d)) (i : O) :
    (reading (through t W i) w : ℝ) = evaluate (W i) (readings t.map w) := by
  rw [through_read,int_cast]
  rfl

theorem through_le (hn : Fintype.card I ≤ p) (hf : Fits B W)
    (ht : t'.Ready L R b) (hl : p*(B*L) ≤ M) :
    Limited t'.query.graph (through t' W) M := by
  intro i e he
  exact (dot_bound hn (hf i) (fun j => ht.2.1 j e he)).trans hl

theorem through_zero (t : Term d I J) (W : O → I → ℤ) {i : O} (hi : W i = 0) :
    through t W i = fun _ => 0 := by
  ext e
  simp [through,dot,hi]

omit [Fintype I] in
theorem norm_bound [Fintype O] {v : O → ℤ} {s : Finset O}
    (hs : s.card ≤ p) (hz : ∀ i ∉ s, v i = 0) (hv : ∀ i, (v i).natAbs ≤ L) :
    normI v ≤ p*L := by
  rw [normI,← sum_subset (subset_univ s) (fun i _ hi => by rw [hz i hi,Int.natAbs_zero])]
  exact (sum_le_sum (fun i _ => hv i)).trans (by simpa using Nat.mul_le_mul_right L hs)

theorem Term.Ready.mono (ht : t'.Ready L R b) (hl : L ≤ M) : t'.Ready M R b :=
  ⟨⟨ht.1.edges.trans hl,fun a ha i => (ht.1.updates a ha i).trans hl,
    fun j a ha => (ht.1.tests j a ha).trans hl,ht.1.allowed⟩,
    fun i a ha => (ht.2.1 i a ha).trans hl,ht.2.2⟩

end VASS.Ordinary.Travel.Pricing
