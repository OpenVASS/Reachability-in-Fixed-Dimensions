import Proofs.Upper.BinaryInput.Search

/-! One binary program and one cutoff coefficient. Its total charge
is bounded on all words, with a sharper physical-width bound on
canonical inputs. -/

namespace VASS.Ordinary.Binary

def decideWord (c : ℕ) (w : Word) : Answer :=
  solve (fun _ => True) WidthPadding.index c w

def wordIndex (w : Word) : ℕ :=
  inputLevel (fun _ => True) WidthPadding.index w

def WordUpper : Prop :=
  ∃ c, ∀ a : ℕ, ∃ b,
    (∀ w, ((decideWord c w).yes = true ↔
        ∃ (d : ℕ) (A : Instance d), encodeInstance A = w ∧ Reachable A) ∧
      (w.length + (decideWord c w).work + 2)^a ≤ timeBound (wordIndex w) b w.length) ∧
    ∀ (d : ℕ) (A : Instance d), 5 ≤ d →
      let w := encodeInstance A
      let B := (w.length + (decideWord c w).work + 2)^a
      ((decideWord c w).yes = true ↔ Reachable A) ∧
      B ≤ cutoff ((d+1)/2) b w.length ∧
      B ≤ cutoff (d/2+1) b w.length ∧
      (d % 2 = 0 → B ≤ cutoff (d/2) b w.length)

theorem word_index_ge (w : Word) : 3 ≤ wordIndex w := by
  unfold wordIndex inputLevel
  cases decodeInstance w with
  | none => exact le_rfl
  | some pair =>
    obtain ⟨d,A⟩ := pair
    simp [WidthPadding.index]

theorem word_upper_of_even (h : EvenBound) : WordUpper := by
  obtain ⟨c,hc⟩ := all_words h
  refine ⟨c,fun a => ?_⟩
  obtain ⟨b,hb⟩ := hc a
  refine ⟨b,fun w => ?_,fun d A hd => ?_⟩
  · have ok := (hb w).1
    simp only [Language,true_and] at ok
    exact ⟨ok,(hb w).2.trans (cutoff_le_timeBound (word_index_ge w) _ _)⟩
  have ok := (hb (encodeInstance A)).1
  rw [language_iff,decode_encode] at ok
  have right : (decideWord c (encodeInstance A)).yes = true ↔ Reachable A :=
    ok.trans (and_iff_right trivial)
  have hw := (hb (encodeInstance A)).2
  rw [inputLevel_encode _ _ A trivial] at hw
  have eq : WidthPadding.index d = (d+1)/2 := by unfold WidthPadding.index ceilingIndex; omega
  rw [eq] at hw
  refine ⟨right,hw,hw.trans (F_index (by omega : (d+1)/2 ≤ d/2+1) _),?_⟩
  intro even
  rw [show (d+1)/2 = d/2 by omega] at hw
  exact hw

end VASS.Ordinary.Binary
