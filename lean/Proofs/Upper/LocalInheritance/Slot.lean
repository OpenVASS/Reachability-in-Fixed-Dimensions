import Proofs.Upper.LocalInheritance.Pooled

/-! At a failed test the cost of the long branch depends on
the pre-store bound. The stored graph size enters the allowance
only after the height is chosen. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {D : ℕ} {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}
variable {t₁ s₀ s₁ u₀ : ℕ} {G' K' : List (Arc d)} {A' : Chunk d}

theorem one_slot (g : ℕ) : ∃ u,
    ∀ e f, ∃ w, ∀ {d L a b c r : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
      3 ≤ r → Reservation.Inherited e c (r-1) → WordAt r c f g → Scene G A H L →
      let V := silentSpace H A.waiting
      SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*r+1 →
      OnSlot G A a b → OfferedList G A a b m → Ledger.Paid T x m →
      Z.Ready G A V T x a b m L → Monotone R →
      Z.Choice G A V T x a b m c (r-1) (fun B => price w (L+B)) R (price g L+elementary u L+1) 1 := by
  obtain ⟨u,hu⟩ := local_cells
  refine ⟨u,?_⟩
  intro e f
  obtain ⟨w,hw⟩ := pooled_choice e f g
  obtain ⟨v,hv,hcost⟩ := slot_size w u
  refine ⟨v,?_⟩
  intro d L a b c r G A H Z T x m R hr ih rule sc V hs hd hslot ho hp hz hR p q z hlen
  let l := price g L + elementary u L
  obtain ⟨i,hi,hlen⟩ := Piece.bisect (le_refl (l+1)) hlen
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
  obtain ⟨B,K,C,o,hupd,hsize,hpool⟩ := hu G A H j sc.dim sc.length sc.updates sc.space sc.active
    hslot (Unraised.mem.mpr ⟨hj,hj'⟩)
  let N := L+K.length+elementary u L
  let U := silentSpace H {j}
  have hL : L ≤ N := by unfold N;omega
  have sc' := sc.store o hL (by unfold N;omega)
  have hc' := o.count.ge
  have hh : ∃ P n, P ≤ N ∧ n ≤ N+1 ∧
      ((∃ D, Entry K C U Z P D N a b ∧ price g D ≤ l) ∨ n ≤ l) ∧ Pooled K C a b P n := by
    rcases hpool with h|h
    · have hs' : SmallKernel (silentSpace U C.waiting) L := by rw [o.silent];exact hs
      exact ⟨L,_,hL,by unfold N;omega,.inl ⟨L,⟨sc.dim,le_rfl,hz.size.1,hL,hupd,hs',h.2⟩,
        Nat.le_add_right ..⟩,h.1⟩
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

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
