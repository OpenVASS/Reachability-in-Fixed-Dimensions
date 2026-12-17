import Statements.CommonGap
import Proofs.Upper.CommonScale.Theorem
import Proofs.Upper.Gap.Choose

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel
variable {I J : Type} {d n a b c e g k l u X Y H : ℕ} {f : Finset ℕ} {Y₀ : Site d}
    {P R W K S Q T B A D L V U M E t r i j : ℕ}

def Site.risks (Y : Site d) :=
  Finset.univ.image fun i => (Y.old i).toNat.size-1

theorem Site.count (Y : Site d) : Y.risks.card ≤ d :=
  Finset.card_image_le.trans (by simp)

theorem Site.separation (h : Avoids Y₀.risks B R) (hr : 0 < R)
    (ha : A < 2^R) (i : Fin d) :
    Y₀.old i ≤ ((2^(B+1) : ℕ) : ℤ) ∨ (A : ℤ) ≤ Y₀.old i := by
  have ht : (Y₀.old i).toNat.size-1 ∈ Y₀.risks :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rcases h _ ht with hl|hl
  · have hh := Nat.size_le.mp (show (Y₀.old i).toNat.size ≤ B+1 by omega)
    left;omega
  · have hh : ¬ (Y₀.old i).toNat < 2^R := fun e => by
      have := Nat.size_le.mpr e;omega
    right;omega

open Finset

theorem union_count [Fintype I] [Fintype J] (Y : J → Site d) (s : I → Finset ℕ)
    (hi : Fintype.card I ≤ L) (hj : Fintype.card J ≤ L) (hf : f.card ≤ L)
    (hs : ∀ i, (s i).card ≤ X) (hu : 1+X+d ≤ D) (hl : L ≤ D) :
    (f ∪ (univ.biUnion s) ∪ (univ.biUnion fun j => (Y j).risks)).card ≤ D*D := by
  have h₁ : (univ.biUnion s).card ≤ L*X := by
    refine card_biUnion_le.trans ?_
    simpa using (sum_le_sum (s := univ) (fun i _ => hs i)).trans
      (by simpa using Nat.mul_le_mul_right X hi : ∑ _ : I, X ≤ L*X)
  have h₂ : (univ.biUnion fun j => (Y j).risks).card ≤ L*d := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (s := univ) (fun j _ => (Y j).count)).trans
      (by simpa using Nat.mul_le_mul_right d hj : ∑ _ : J, d ≤ L*d)
  refine (card_union_le ..).trans ((Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add hf h₁)) h₂).trans ?_)
  have hh := Nat.mul_le_mul hl hu
  rw [mul_add,mul_add,mul_one] at hh
  exact hh

end VASS.Ordinary.Raw.Terminal
