import Statements.RankDefect
import Proofs.Upper.FullPayment.Theorem

/-! Select on any smaller graph containing the old word. The estimation
of cuts and of the exact store uses only that graph. The placements
are then made in the original graph. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z : ℕ}

open Budget Function

theorem Reads.self (hc : C.Good G s h U) : Reads G C G :=
  ⟨List.Subset.refl _,hc.run.subset,le_rfl⟩

theorem Reads.run (hs : Reads G C K) (hc : C.Good G s h U) :
    Run K C.start C.word C.finish :=
  hc.run.restrict hs.2.1

theorem reads_cuts :
    ∃ c, ∀ {d : ℕ} (G K : List (Arc d)) (C : Chunk d) (L s h U r k : ℕ),
      d ≤ L → G.length ≤ L → BoundUpdates G L → C.Good G s h U → 2 ≤ r → d+1 ≤ k →
      Reads G C K → (LocalProjection K C.waiting C.after r ∨
        (rankOn (cycleSpace K) C.waiting ≤ r+1 ∧ K.length+d+1 ≤ k)) →
      WithinCuts G C.waiting C.start.pc C.finish.pc (marking C.start) C.word
        (selectionCost c r k (L+s)) := by
  obtain ⟨a,ha⟩ := local_visits
  obtain ⟨b,hb⟩ := selection_store
  let c := a+b+1
  refine ⟨c,?_⟩
  intro d G K C L s h U r k hd hl hv hc hr hk hs hp
  have hk' : 1 ≤ k := by omega
  have hw := hs.run hc
  have h₁ := hs.2.2.trans hl
  have h₂ : BoundUpdates K L := fun _ e => hv _ (hs.1 e)
  apply WithinCuts.includeGraph (K := K) _ hs.1
  rcases hp with hp | ⟨hp,hn⟩
  · have h' := ha K C.waiting C.after C.start C.finish C.word L s s r hd h₁ h₂
      hc.progress.1 hw hc.entry hc.remainder hr hp
    exact h'.grow ((selectionCost.mono le_rfl le_rfl hk le_rfl).trans
      ((scale_cost hr hk' (by omega : L+s+s ≤ L+s+(L+s))).trans
        (selectionCost.mono (by unfold c;omega) le_rfl le_rfl le_rfl)))
  let Y := L+s+(b+1)
  let X := F r Y
  have hY : L+1 ≤ Y := by unfold Y;omega
  have hh : Y ≤ X := le_F ..
  have h' := hb K C.waiting _ _ (marking C.start) C.word K.length L r X le_rfl h₂ hr
    (by omega) (by omega) (by omega)
    ((F_two_mul (by omega : K.length ≤ Y) (by omega : L ≤ Y)).trans (F_index hr _))
    (by unfold Y at *;omega) hw.walk (actual hw (fun _ _ => rfl))
    (fun _ h => Int.ofNat_le.mpr ((hc.entry _ h).trans (by unfold Y at *;omega)))
  have hB : (F r)^[b*k] X ≤ selectionCost (b+1) r k (L+s) := by
    unfold selectionCost X Y
    rw [Nat.add_mul,one_mul,iterate_add_apply]
    exact iter_both (le_refl r) le_rfl (iterate_nat_le (le_F r) hk' _)
  exact (h'.2 hp).grow ((iter_both (le_refl r) (Nat.mul_le_mul_left b hn) le_rfl).trans
    (hB.trans (selectionCost.mono (by unfold c;omega) le_rfl le_rfl le_rfl)))

theorem reads_selection :
    ∃ c, ∀ {d : ℕ} (G K : List (Arc d)) (C : Chunk d) (L s h U r k : ℕ),
      d ≤ L → G.length ≤ L → BoundUpdates G L → C.Good G s h U → 2 ≤ r → d+1 ≤ k →
      Reads G C K → (LocalProjection K C.waiting C.after r ∨
        (rankOn (cycleSpace K) C.waiting ≤ r+1 ∧ K.length+d+1 ≤ k)) →
      ∃ t, Selected G Finset.univ C (selectionCost c r k (L+s))
        (selectionCost c r k (L+s+U)) t := by
  obtain ⟨c,hc⟩ := reads_cuts
  obtain ⟨b,hb⟩ := Placed.cost_ceiling
  refine ⟨c+b+2,?_⟩
  intro d G K C L s h U r k hd hl hv hgood hr hk hs hp
  have hk' : 1 ≤ k := by omega
  let B := selectionCost c r k (L+s)
  have hu := hc G K C L s h U r k hd hl hv hgood hr hk hs hp
  have hLB : L ≤ B := (Nat.le_add_right L s).trans
    ((Nat.le_add_right ..).trans (selectionCost.ge ..))
  obtain ⟨h₁,h₂⟩ := hb d L B U hd hLB
  apply WithinCuts.select hgood hl hv hu
  · exact h₁.trans (selectionCost.compose hr hk' le_rfl)
  have h₃ : max B U ≤ selectionCost c r k (L+s+U) :=
    max_le (selectionCost.mono le_rfl le_rfl le_rfl (Nat.le_add_right ..))
      ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (selectionCost.ge ..)))
  exact (h₂.trans (elementary_mono b h₃)).trans (selectionCost.compose hr hk' le_rfl)

end VASS.Ordinary.Raw.Terminal.Outer
