import Proofs.Upper.SignedEliminate.Simulation
import Proofs.Upper.Eliminate.Uniform
import Proofs.Upper.MixedDescent.Six
import Proofs.Upper.Accounting.Uniform
import Statements.Eight

/-! Uniform bounds after storing a signed reading and deleting a
physical counter. The already proved six- and eight-counter
theorems give unconditional instances at widths seven and nine. -/

namespace VASS.Ordinary

open Bounds Eliminate

private theorem signed_size_le {d : ℕ} (i : Fin (d+1)) (f : Row (d+1)) (B : ℕ)
    (A : Instance (d+1)) : (signedRemove i f B A).size ≤ (Store.liftInstance A f B).size := by
  let H := Store.liftInstance A f B
  have hl : ((H.graph.filter (legal B)).map (dropArc i)).length ≤ H.graph.length := by
    rw [List.length_map]
    exact List.length_filter_le ..
  have hs : ((H.graph.filter (legal B)).map Arc.size).sum ≤ (H.graph.map Arc.size).sum :=
    (List.filter_sublist.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_succ _) hl) (config_size i _)) (config_size i _)) ((graph_size i _).trans hs)

private theorem signed_size_uniform (c : ℕ) :
    ∃ b, ∀ {d : ℕ} (A : Instance (d+1)) (i : Fin (d+1)) (f : Row (d+1)),
      (Linear.read f A.source.stock).natAbs ≤ elementary c A.size →
      (Linear.read f A.target.stock).natAbs ≤ elementary c A.size →
      (signedRemove i f (elementary c A.size) A).size ≤ elementary b A.size := by
  obtain ⟨b,hb⟩ := size_uniform c
  refine ⟨b,?_⟩
  intro d A i f hx hy
  apply le_trans (signed_size_le i f _ A)
  apply le_trans (Store.instance_size A hx hy)
  apply le_trans _ (hb A.size)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 (Nat.succ_le_succ A.count_le))) _)

private theorem signed_transfer {P : ℕ → Prop}
    (h : WitnessBound (fun d _ => P d) floorIndex) (c : ℕ) :
    WitnessBound (fun d A => oddSignedShallow c d A ∧ P (d-1)) floorIndex := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := signed_size_uniform c
  obtain ⟨k,hk⟩ := (Price.basic.elementary b).elementary a
  refine ⟨k,?_⟩
  rintro d A ⟨⟨hd,ho,he⟩,hP⟩ hr
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨i,f,w,hp,hw,hbox⟩ := he hr
  obtain ⟨hx,hy⟩ := hbox.endpoints hw
  let R := signedRemove i f (elementary c A.size) A
  have hR : Reachable R := (signed_complete (i := i) hw hbox).reachable
  have ht := ha d R (by simpa using hP) hR
  have hl : elementary a R.size ≤ elementary k A.size :=
    (elementary_mono a (hb A i f hx hy)).trans (hk _)
  rw [show floorIndex (d+1) = floorIndex d by unfold floorIndex; omega]
  exact (signed_sound hp hx hy _ ht).mono (F_mono _ hl)

theorem EvenBound.odd_signed_shallow (h : EvenBound) (c : ℕ) :
    WitnessBound (oddSignedShallow c) floorIndex := by
  obtain ⟨k,hk⟩ := signed_transfer h c
  refine ⟨k,fun d A hd hr => hk d A ⟨hd,?_⟩ hr⟩
  obtain ⟨h₇,hodd,_⟩ := hd
  omega

theorem odd_signed_shallow_search {c : ℕ} {P : ∀ d, Instance d → Prop}
    (h : WitnessBound P floorIndex) (hp : ∀ d A, P d A → oddSignedShallow c d A) :
    SearchBound P floorIndex := by
  apply WitnessBound.search h
  intro d A hd
  have := A.width_le
  have ⟨hs,_,_⟩ := hp d A hd
  unfold floorIndex
  omega

theorem EvenBound.odd_signed_shallow_search (h : EvenBound) (c : ℕ) :
    SearchBound (oddSignedShallow c) floorIndex :=
  Ordinary.odd_signed_shallow_search (h.odd_signed_shallow c) fun _ _ h => h

theorem seven_signed_shallow (c : ℕ) :
    WitnessBound (fun d A => d = 7 ∧ oddSignedShallow c d A) floorIndex := by
  obtain ⟨k,hk⟩ := signed_transfer six_upper.1 c
  exact ⟨k,fun d A ⟨he,hd⟩ hr => hk d A ⟨hd,by exact he ▸ rfl⟩ hr⟩

theorem seven_signed_shallow_search (c : ℕ) :
    SearchBound (fun d A => d = 7 ∧ oddSignedShallow c d A) floorIndex :=
  odd_signed_shallow_search (seven_signed_shallow c) fun _ _ h => h.2

private theorem six_or_eight (eight : EightUpper) :
    WitnessBound (fun d _ => d = 6 ∨ d = 8) floorIndex := by
  obtain ⟨a,ha⟩ := six_upper.1
  obtain ⟨b,hb⟩ := eight.1
  refine ⟨max a b,?_⟩
  rintro d A (h₆ | h₈) h
  · exact (ha d A h₆ h).mono (F_mono _ (Budget.elementary_index (le_max_left a b) _))
  · exact (hb d A h₈ h).mono (F_mono _ (Budget.elementary_index (le_max_right a b) _))

theorem seven_or_nine_signed_shallow (eight : EightUpper) (c : ℕ) :
    WitnessBound (fun d A => (d = 7 ∨ d = 9) ∧ oddSignedShallow c d A) floorIndex := by
  obtain ⟨k,hk⟩ := signed_transfer (six_or_eight eight) c
  exact ⟨k,fun d A ⟨he,hd⟩ hr => hk d A ⟨hd,by omega⟩ hr⟩

theorem seven_or_nine_signed_shallow_search (eight : EightUpper) (c : ℕ) :
    SearchBound (fun d A => (d = 7 ∨ d = 9) ∧ oddSignedShallow c d A) floorIndex :=
  odd_signed_shallow_search (seven_or_nine_signed_shallow eight c) fun _ _ h => h.2

end VASS.Ordinary
