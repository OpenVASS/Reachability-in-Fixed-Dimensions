import Proofs.Upper.Gains.Alternative
import Proofs.Upper.Gains.OneSide
import Proofs.Upper.Eliminate.Odd

/-! A bounded price report on failure of the simultaneous gain test.
The elementary factor is chosen before the size of the port values. -/

namespace VASS.Ordinary

open Bounds

theorem one_sided : OneSided := by
  have hs := Price.basic
  have hw := Gain.weight_elementary
  have he : Within Price.family Price.entry :=
    hs.mul (hw.mul ((Within.const 2).pow hs))
  obtain ⟨c,hc⟩ := hw.pair ((hs.mul hw).add (hs.mul he))
  refine ⟨c,?_⟩
  intro d A rev S hn
  rcases Gain.quantitative A rev S with ⟨cs,hcs,_⟩|⟨f,hf,hb⟩
  · exact (hn ⟨cs,hcs⟩).elim
  refine ⟨f,hf,hb.mono (hc _).1,?_⟩
  intro M x y z u v hu hv hm
  have hp (j) : (signed (!rev) f j).natAbs ≤ Price.weight A.size := by
    rw [signed_abs]
    exact hb j
  have h₀ : ∀ a ∈ A.graph, (pairing (signed (!rev) f) a.change).natAbs ≤ Price.entry A.size :=
    fun _ ha => (pairing_bound hp (fun j => (A.change_lt ha j).le)).trans
      (Nat.mul_le_mul_right _ A.width_le)
  apply le_trans (hf.loss h₀ hu hv)
  apply le_trans (Nat.add_le_add (hf.endpoint hb hm) (Nat.mul_le_mul_right _ A.count_le))
  apply le_trans _ (Nat.mul_le_mul_left (M+1) (hc A.size).2)
  rw [Nat.mul_add (M+1),Nat.mul_comm d,Nat.mul_comm (Price.weight A.size) M,
    Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_succ _) (by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ A.width_le)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem oddFailedGain.subset {d : ℕ} {A : Instance d} (h : oddFailedGain d A) :
    oddControlled d A := by
  obtain ⟨hd,ho,rev,S,hn⟩ := h
  have hp := not_iff_not.mpr (cycle_alternative A.graph rev S) |>.mp hn
  obtain ⟨f,hf⟩ := Classical.not_not.mp hp
  obtain ⟨i,_,hi⟩ := hf.controlled
  exact ⟨hd,ho,i,hi⟩

theorem EvenBound.failed_gain (h : EvenBound) : WitnessBound oddFailedGain floorIndex := by
  obtain ⟨c,hc⟩ := h.odd_controlled
  exact ⟨c,fun d A he => hc d A he.subset⟩

theorem EvenBound.failed_gain_search (h : EvenBound) : SearchBound oddFailedGain floorIndex := by
  obtain ⟨c,b,hb⟩ := h.odd_controlled.search
  exact ⟨c,b,fun d A he => hb d A he.subset⟩

end VASS.Ordinary
