import Proofs.Upper.AdvanceSupport.Step

namespace VASS.Linear.Greedy

theorem Blocks.complete {X I : Type} {S : Finset I} {f : X → I} {n : ℕ} {w : List X}
    (h : Blocks f S n w) : Complete f S n w := by
  induction h with
  | nil => exact .nil
  | cons hf _ _ ih => exact .cons hf ih

end VASS.Linear.Greedy

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

/-- Each section reaches a new tested coordinate. A complete prefix
through its first positive occurrence can be placed on that section.
Repeat on the original assignment, with the earlier stock as credit.
The convex combination consumes no more than the original variation. -/
theorem Advance.discover (hs : Greedy.Uses f S cs) (ha : Assigned f C cs p)
    (hp : Paid T 0 p) (hz : Separated T p) (he : ∀ i ∈ T, expense p i ≤ B)
    (hd : Greedy.Complete f S n ds) (hr : R ⊆ T) (hn : R.card ≤ n)
    (hb : ∀ i ∈ T, 0 ≤ b i) (hk : ∀ i ∈ T \ R, (B : ℝ) ≤ b i) :
    ∃ r t, Advance f C T b 0 cs ds p r t ∧
      ∀ u, u <+: p → ∀ i ∈ R, 0 < u.sum i → 1 ≤ (((B : ℝ)+1)+1)^n * r.sum i := by
  induction hd generalizing R b with
  | nil =>
    obtain rfl := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    exact ⟨_,_,Advance.idle ha hp hb [],by simp⟩
  | @cons ds es n hf _ ih =>
    by_cases hu : Touches R p
    · obtain ⟨i,hi,r,t,h,he'⟩ := Advance.phase hs hf ha hp hz he hr hb hk hu
      obtain ⟨h₁,h₂⟩ := h.next he' hk
      have hn' : (R.erase i).card ≤ n := by
        have := Finset.card_erase_add_one hi
        omega
      obtain ⟨r',t',hg,hg'⟩ := ih ((Finset.erase_subset _ _).trans hr) hn' h₁ h₂
      obtain ⟨r'',t'',ht,ht'⟩ := h.step hg (le_add_of_nonneg_left (Nat.cast_nonneg _)) n
      refine ⟨_,_,ht,fun u hw j hj hv => ht' j (hr hj) ?_⟩
      by_cases hj' : j = i
      · exact .inl (hj'.symm ▸ he')
      exact .inr (hg' u hw _ (Finset.mem_erase.mpr ⟨hj',hj⟩) hv)
    exact ⟨_,_,Advance.idle ha hp hb _,fun u hw j hj hv => (hu ⟨u,hw,j,hj,hv⟩).elim⟩

theorem advance_support : AdvanceSupport := by
  intro d X I f S C T B cs ds p hs hd ha hp hz he
  rw [show (B : ℝ)+2 = B+1+1 by ring]
  exact Advance.discover hs ha hp hz he hd (Finset.Subset.refl _) le_rfl (fun _ _ => le_rfl)
    (by simp)

end VASS.Linear.Ledger
