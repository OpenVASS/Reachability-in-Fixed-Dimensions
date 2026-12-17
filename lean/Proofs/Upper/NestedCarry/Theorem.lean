import Proofs.Upper.NestedCarry.Induction

/-! Unrestricted eight-counter reachability and the reduction of
the uniform even theorem to requests at higher predecessor indices. -/

namespace VASS.Ordinary

open Budget Raw Raw.Terminal Raw.Terminal.Mixed

theorem close_nested {D : ℕ → Prop} (h : Pair.BatchPairs D) :
    ∃ t c, ∀ m, 3 ≤ m → (∀ i, 3 ≤ i → i ≤ m → D i) →
      ∀ {d L : ℕ} {s : Chain d}, d = 2*m+2 → s.Problem L →
        s.Closed (cutoff (m+1) c (max L t)) := by
  obtain ⟨b,hb⟩ := carry_base
  obtain ⟨f,a,l,base,scans⟩ := h b
  obtain ⟨t,c,hc⟩ := Pair.joint_descent a l f b hb base
  exact ⟨t,c,fun m hm hD => hc m hm (fun i hi h => scans i hi (hD i hi h.le) false)
    (scans m hm (hD m hm le_rfl) true)⟩

theorem eight_upper : EightUpper := by
  obtain ⟨t,c,hc⟩ := close_nested Pair.batch_three
  have h : WitnessBound eightCase floorIndex := by
    apply Pair.from_chains c t
    intro d A hd
    refine ⟨d,width_cap A,?_⟩
    intro L s hs _
    unfold eightCase at hd
    rw [show floorIndex d = 4 by rw [hd];rfl]
    exact hc 3 le_rfl (fun _ h₁ h₂ => le_antisymm h₂ h₁) hd hs
  refine ⟨h,h.search ?_⟩
  intro d A hd
  have := A.width_le
  unfold eightCase at hd
  unfold floorIndex
  omega

theorem even_from_batches (batches : Pair.BatchAll) :
    EvenBound ∧ SearchBound evenCase floorIndex := by
  obtain ⟨t,c,hc⟩ := close_nested batches
  obtain ⟨g,hg⟩ := six_chain
  suffices h : EvenBound from ⟨h,h.search⟩
  apply Pair.from_chains (g+c) t
  intro d A hd
  refine ⟨d,width_cap A,?_⟩
  intro L s hs _
  unfold evenCase at hd
  by_cases he : d = 6
  · rw [show floorIndex d = 3 by unfold floorIndex;omega]
    have h₀ : s.Closed (cutoff 3 g (max L 0)) := by
      rw [max_eq_left (Nat.zero_le _)]
      exact hg s he hs
    exact Pair.resize (Nat.le_add_right ..) (Nat.zero_le _) h₀
  let m := d/2-1
  have hm : 3 ≤ m := by unfold m;omega
  have eq : d = 2*m+2 := by unfold m;omega
  have goal := hc m hm (fun _ _ _ => trivial) eq hs
  rw [show floorIndex d = m+1 by unfold floorIndex m;omega]
  exact Pair.resize (Nat.le_add_left ..) le_rfl goal

theorem even_from_nested : EvenFromNested :=
  fun higher => even_from_batches (Pair.batch_all higher)

end VASS.Ordinary
