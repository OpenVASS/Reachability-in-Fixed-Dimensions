import Proofs.Upper.BinaryInput.Search
import Proofs.Upper.HalfIndex.Uniform

/-! The two binary input strategies differ in the index selected
after decoding. A common cutoff coefficient serves both strategies. -/

namespace VASS.Ordinary.Binary

open Bounds

def solveCeiling (c : ℕ) (w : Word) : Answer :=
  solve (fun d => 5 ≤ d) ceilingIndex c w

def solveFloor (c : ℕ) (w : Word) : Answer :=
  solve (fun d => 6 ≤ d) floorIndex c w

private theorem charged_words (b a : ℕ) :
    ∃ e, ∀ {d : ℕ} (A : Instance d) {k work : ℕ},
      2 ≤ k → k ≤ A.size → work ≤ cutoff k b A.size →
      let w := encodeInstance A
      (w.length + ((decodeWithWork w).2 + work) + 2)^a ≤ cutoff k e w.length := by
  obtain ⟨q, hDecoder⟩ := decoder_work_le
  have hs : Within clocks Parameters.s :=
    ⟨0, fun p => cutoff_ge p.k 0 p.s⟩
  have hw : Within clocks (fun p => cutoff p.k b p.s) := ⟨b, fun _ => le_rfl⟩
  have hp := (hs.add (.const 2)).pow (.const q)
  obtain ⟨e, he⟩ := ((hs.add (hp.add hw)).add (.const 2)).pow (.const a)
  refine ⟨e, ?_⟩
  intro d A k work hk hks hb
  let w := encodeInstance A
  have hsize := size_le_length_encode A
  let p : Parameters := ⟨k, w.length, hk, hks.trans hsize⟩
  have hwork : work ≤ cutoff k b w.length :=
    hb.trans (F_mono _ (elementary_mono _ hsize))
  apply le_trans _ (he p)
  exact Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add (hDecoder w) hwork) _) _) a

theorem shared_encoded_cutoff (he : EvenBound) (ho : OddComponentBound) :
    ∃ c, ∀ a : ℕ, ∃ b,
      (∀ (d : ℕ) (A : Instance d), 5 ≤ d →
        let w := encodeInstance A
        let r := solveCeiling c w
        (r.yes = true ↔ Reachable A) ∧
          (w.length + r.work + 2)^a ≤ cutoff (ceilingIndex d) b w.length) ∧
      (∀ (d : ℕ) (A : Instance d), halfCase d A →
        let w := encodeInstance A
        let r := solveFloor c w
        (r.yes = true ↔ Reachable A) ∧
          (w.length + r.work + 2)^a ≤ cutoff (floorIndex d) b w.length) := by
  obtain ⟨c, b, h⟩ := shared_cutoff he ho
  refine ⟨c, fun a => ?_⟩
  obtain ⟨e, hcharge⟩ := charged_words b a
  have lift {allowed : ℕ → Prop} [DecidablePred allowed] {level : ℕ → ℕ}
      {d : ℕ} (A : Instance d) (ha : allowed d)
      (hc : (5 ≤ d ∧ level d = ceilingIndex d) ∨ (halfCase d A ∧ level d = floorIndex d))
      (hk : 2 ≤ level d) (hs : level d ≤ A.size) :
      let w := encodeInstance A
      let r := solve allowed level c w
      (r.yes = true ↔ Reachable A) ∧
        (w.length + r.work + 2)^a ≤ cutoff (level d) e w.length := by
    have hRun := (h d A (level d) hc).2
    dsimp only
    rw [solve_encode allowed level A c ha]
    exact ⟨hRun.1, hcharge A hk hs hRun.2⟩
  refine ⟨e, ?_, ?_⟩
  · intro d A hd
    have hwidth := A.width_le
    exact lift (allowed := fun i => 5 ≤ i) (level := ceilingIndex) A hd
      (Or.inl ⟨hd, rfl⟩) (by unfold ceilingIndex; omega) (by unfold ceilingIndex; omega)
  · intro d A hd
    have hwidth := A.width_le
    have hdim := hd.1
    exact lift (allowed := fun i => 6 ≤ i) (level := floorIndex) A hdim
      (Or.inr ⟨hd, rfl⟩) (by unfold floorIndex; omega) (by unfold floorIndex; omega)

theorem shared_encoded_work (he : EvenBound) (ho : OddComponentBound) :
    ∃ c, ∀ a : ℕ, ∃ b,
      (∀ (d : ℕ) (A : Instance d), 5 ≤ d →
        let w := encodeInstance A
        let r := solveCeiling c w
        (r.yes = true ↔ Reachable A) ∧
          (w.length + r.work + 2)^a ≤ timeBound (ceilingIndex d) b w.length) ∧
      (∀ (d : ℕ) (A : Instance d), halfCase d A →
        let w := encodeInstance A
        let r := solveFloor c w
        (r.yes = true ↔ Reachable A) ∧
          (w.length + r.work + 2)^a ≤ timeBound (floorIndex d) b w.length) := by
  obtain ⟨c, h⟩ := shared_encoded_cutoff he ho
  refine ⟨c, fun a => ?_⟩
  obtain ⟨b, hCeiling, hFloor⟩ := h a
  refine ⟨b, ?_, ?_⟩
  · intro d A hd
    have hk : 3 ≤ ceilingIndex d := by unfold ceilingIndex; omega
    exact ⟨(hCeiling d A hd).1, (hCeiling d A hd).2.trans (cutoff_le_timeBound hk _ _)⟩
  · intro d A hd
    have hdim := hd.1
    have hk : 3 ≤ floorIndex d := by unfold floorIndex; omega
    exact ⟨(hFloor d A hd).1, (hFloor d A hd).2.trans (cutoff_le_timeBound hk _ _)⟩

end VASS.Ordinary.Binary
