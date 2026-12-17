import Proofs.Upper.ReservedInheritance.Pooled

/-! The first peak test in one original component. The count
chosen before the current height includes the width of the
outside pool. On a failure this width does not change. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}
variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

namespace Reservation

theorem one_slot (g : ℕ) :
    ∃ k, ∀ e f, ∃ w, ∀ {d L a b c r : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
      3 ≤ r → Inherited e c (r-1) → LongAt r c f g → Scene G A H L →
      let V := silentSpace H A.waiting
      SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*r+1 →
      OnSlot G A a b → OfferedList G A a b m → Ledger.Paid T x m →
      Z.Ready G A V T x a b m L → Monotone R →
      Z.Choice G A V T x a b m c (r-1) (fun B => price w (L+B)) R (elementary k L) 1 := by
  obtain ⟨u,hu⟩ := strip_cells
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨k,hk⟩ := (((((h.add h).add (h.add (.const 1))).elementary g).add
    (h.elementary u)).add (.const 1))
  refine ⟨k,?_⟩
  intro e f
  obtain ⟨w,hw⟩ := pooled_choice e f g
  obtain ⟨v,hv,hcost⟩ := slot_size w u
  refine ⟨v,?_⟩
  intro d L a b c r G A H Z T x m R hr ih rule sc V hs hd hslot ho hp hz hR p q z hlen
  let l := elementary g (L+L+(L+1)) + elementary u L
  obtain ⟨i,hi,hlen⟩ := Piece.bisect (show l+1 ≤ elementary k L from hk L) hlen
  by_cases hit : AllRaised G A (R i) b
  · have hcap := (hcost d L 0 (R p) 0 sc.dim (Nat.zero_le _) (Nat.zero_le _)).1
    have hm : 1 ≤ price v (L+R p) :=
      (show 1 ≤ L+R p+v by omega).trans (selectionCost.ge ..)
    refine ⟨p,i,hi,?_⟩
    rw [one_mul]
    exact hz.ordinary (RankSelection.Plan.single
      (Piece.success sc.length sc.updates hslot ho hp hit hcap hm) (by omega) hm)
  unfold AllRaised at hit
  push Not at hit
  obtain ⟨j,hj,hj'⟩ := hit
  obtain ⟨B,K,C,o,_,hsize,hpool⟩ := hu G A H j sc.dim sc.length sc.updates sc.space sc.active
    hslot (Unraised.mem.mpr ⟨hj,hj'⟩)
  let N := L+K.length+elementary u L
  let U := silentSpace H {j}
  have hL : L ≤ N := by unfold N;omega
  have sc' := sc.store o hL (by unfold N;omega)
  have hc' := o.count.ge
  have hh : ∃ P n, P ≤ N ∧ n ≤ N+1 ∧
      (elementary g (d+P+Z.width) ≤ l ∨ n ≤ l) ∧ Pooled K C a b P n := by
    rcases hpool with h|h
    · have he : d+L+Z.width ≤ L+L+(L+1) := Nat.add_le_add
        (Nat.add_le_add_right sc.dim _) hz.size.1
      exact ⟨L,_,hL,by unfold N;omega,
        .inl ((elementary_mono g he).trans (Nat.le_add_right ..)),h⟩
    exact ⟨L+K.length,_,by unfold N;omega,by unfold N;omega,.inr (Nat.le_add_left ..),h⟩
  obtain ⟨P,n,hP,hn,hk',hpo⟩ := hh
  have hs' : SmallKernel (silentSpace U C.waiting) N := by
    rw [o.silent];exact hs.mono hL
  have hd' : rankOn U C.waiting + rankOn (silentSpace U C.waiting) T ≤ 2*r := by
    rw [o.silent];have := o.projected;unfold U;unfold V at hd;omega
  have hz' := hz.store o.toOfferStore hc' hL
  unfold V at hz'
  rw [←o.silent] at hz'
  obtain ⟨i',j',⟨h₁,h₂,h₃⟩,ans⟩ := hw K C U Z T x m R hr ih rule sc' hs' hd' hP hn hk'
    hpo ((o.lists hc').mp ho) hp hz' hR i q z hlen
  have hm := (hcost d L (R i) (R i') K.length sc.dim (hR h₁) hsize).2
  refine ⟨i',j',⟨((Nat.le_add_right ..).trans hi.2.2).trans h₁,h₂,h₃⟩,?_⟩
  rw [o.silent] at ans
  exact (ans.lift o.toOfferStore hc').relax le_rfl (Nat.mul_le_mul_left _ hm) hm le_rfl

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
