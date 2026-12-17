import Proofs.Upper.BinaryInput.DecodeWork
import Proofs.Upper.WidthPadding.Bridge
import Proofs.Upper.Uniform

/-! A single binary input program for a dimension predicate. Rejected
words include every malformed encoding. Charge the parser on all
inputs and the complete cutoff and search work for admitted instances.
Dimension selection is a parameter. No cost model for an arbitrary
predicate is assumed. -/

namespace VASS.Ordinary.Binary

open Bounds

def Language (allowed : ℕ → Prop) (w : Word) : Prop :=
  ∃ (d : ℕ) (A : Instance d), allowed d ∧ encodeInstance A = w ∧ Reachable A

variable (allowed : ℕ → Prop) [DecidablePred allowed] (level : ℕ → ℕ)

/-- Use a fixed small level on malformed words and excluded dimensions. -/
def inputLevel (w : Word) : ℕ :=
  match decodeInstance w with
  | none => 3
  | some ⟨d,_⟩ => if allowed d then level d else 3

private def dispatch (c : ℕ) (z : Option (Σ d, Instance d)) : Answer :=
  match z with
  | none => ⟨false,0⟩
  | some ⟨d,A⟩ => if allowed d then A.decideWith (level d) c else ⟨false,0⟩

def solve (c : ℕ) (w : Word) : Answer :=
  let z := decodeWithWork w
  let r := dispatch allowed level c z.1
  ⟨r.yes, z.2 + r.work⟩

omit [DecidablePred allowed] in
theorem language_iff (w : Word) :
    Language allowed w ↔
      match decodeInstance w with
      | none => False
      | some ⟨d,A⟩ => allowed d ∧ Reachable A := by
  constructor
  · rintro ⟨d,A,ha,rfl,hr⟩
    rw [decode_encode]
    exact ⟨ha,hr⟩
  · cases hd : decodeInstance w with
    | none => exact False.elim
    | some a =>
      obtain ⟨d,A⟩ := a
      exact fun h => ⟨d,A,h.1,decode_canonical hd,h.2⟩

theorem inputLevel_encode {d : ℕ} (A : Instance d) (ha : allowed d) :
    inputLevel allowed level (encodeInstance A) = level d := by
  simp [inputLevel,decode_encode,ha]

theorem solve_encode {d : ℕ} (A : Instance d) (c : ℕ) (ha : allowed d) :
    let r := A.decideWith (level d) c
    solve allowed level c (encodeInstance A) =
      ⟨r.yes, (decodeWithWork (encodeInstance A)).2 + r.work⟩ := by
  simp [solve,decoder_result,decode_encode,dispatch,ha]

private theorem dispatch_bound
    (h : SearchBound (fun d _ => allowed d) level) :
    ∃ c b, ∀ w,
      ((dispatch allowed level c (decodeInstance w)).yes = true ↔ Language allowed w) ∧
      (dispatch allowed level c (decodeInstance w)).work ≤ cutoff (inputLevel allowed level w) b w.length := by
  obtain ⟨c,b,hc⟩ := h
  refine ⟨c,b,fun w => ?_⟩
  rw [language_iff]
  unfold dispatch inputLevel
  cases hd : decodeInstance w with
  | none => simp
  | some a =>
    obtain ⟨d,A⟩ := a
    by_cases ha : allowed d
    · simp only [ha,if_true,true_and]
      obtain ⟨hr,hw⟩ := hc d A ha
      exact ⟨hr,hw.trans (F_mono _ (elementary_mono _ (decode_size_bounds hd).1))⟩
    · simp [ha]

theorem inputLevel_ge (hl : ∀ d, allowed d → 2 ≤ level d) (w : Word) :
    2 ≤ inputLevel allowed level w := by
  unfold inputLevel
  cases decodeInstance w with
  | none => exact (by decide : 2 ≤ 3)
  | some a =>
    obtain ⟨d,A⟩ := a
    by_cases ha : allowed d
    · simpa [ha] using hl d ha
    · simp [ha]

theorem solve_bound (h : SearchBound (fun d _ => allowed d) level)
    (hl : ∀ d, allowed d → 2 ≤ level d) :
    ∃ c b, ∀ w,
      ((solve allowed level c w).yes = true ↔ Language allowed w) ∧
      (solve allowed level c w).work ≤ cutoff (inputLevel allowed level w) b w.length := by
  obtain ⟨c,b,hc⟩ := dispatch_bound allowed level h
  obtain ⟨a,ha⟩ := decoder_work_le
  let B : Family Word := ⟨fun b w => cutoff (inputLevel allowed level w) b w.length,
    fun b w => cutoff_two (inputLevel_ge allowed level hl w) b w.length⟩
  have hn : Within B List.length := ⟨0,fun w => cutoff_ge _ 0 _⟩
  have hw : Within B (fun w => (dispatch allowed level c (decodeInstance w)).work) :=
    ⟨b,fun w => (hc w).2⟩
  obtain ⟨b',hb⟩ := (((hn.add (.const 2)).pow (.const a)).add hw)
  refine ⟨c,b',fun w => ?_⟩
  simp only [solve,decoder_result]
  exact ⟨(hc w).1,(Nat.add_le_add_right (ha w) _).trans (hb w)⟩

def EncodedSearch : Prop :=
  ∃ c, ∀ a : ℕ, ∃ b, ∀ w,
    let r := solve allowed level c w
    (r.yes = true ↔ Language allowed w) ∧
    (w.length + r.work + 2)^a ≤ cutoff (inputLevel allowed level w) b w.length

theorem encoded_search (h : SearchBound (fun d _ => allowed d) level)
    (hl : ∀ d, allowed d → 2 ≤ level d) : EncodedSearch allowed level := by
  obtain ⟨c,b,hc⟩ := solve_bound allowed level h hl
  let B : Family Word := ⟨fun b w => cutoff (inputLevel allowed level w) b w.length,
    fun b w => cutoff_two (inputLevel_ge allowed level hl w) b w.length⟩
  have hn : Within B List.length := ⟨0,fun w => cutoff_ge _ 0 _⟩
  have hw : Within B (fun w => (solve allowed level c w).work) := ⟨b,fun w => (hc w).2⟩
  refine ⟨c,fun a => ?_⟩
  obtain ⟨b',hb⟩ := ((hn.add hw).add (.const 2)).pow (.const a)
  exact ⟨b',fun w => ⟨(hc w).1,hb w⟩⟩

/-- The elementary padding of the upper bound fits the predecessor
padding in the hierarchy for every level at least three. -/
theorem cutoff_le_timeBound {k : ℕ} (hk : 3 ≤ k) (b n : ℕ) :
    cutoff k b n ≤ timeBound k b n := by
  apply F_mono
  suffices ∀ i : ℕ, (F 2)^[i] (n+b) ≤ (F (k-1))^[i] (n+b) from this b
  intro i
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (F_index (by omega : 2 ≤ k-1) _).trans (F_mono _ ih)

theorem EncodedSearch.encoded_work (h : EncodedSearch allowed level)
    (hl : ∀ d, allowed d → 3 ≤ level d) :
    ∃ c, ∀ a : ℕ, ∃ b, ∀ (d : ℕ) (A : Instance d), allowed d →
      let w := encodeInstance A
      (w.length + (solve allowed level c w).work + 2)^a ≤ timeBound (level d) b w.length := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun a => ?_⟩
  obtain ⟨b,hb⟩ := hc a
  refine ⟨b,fun d A ha => ?_⟩
  have hw := (hb (encodeInstance A)).2
  rw [inputLevel_encode allowed level A ha] at hw
  exact hw.trans (cutoff_le_timeBound (hl d ha) _ _)

theorem half_dimension (h : EvenBound) :
    EncodedSearch (fun d => 6 ≤ d ∧ d % 2 = 0) floorIndex ∧
    EncodedSearch (fun d => 5 ≤ d) ceilingIndex := by
  constructor
  · apply encoded_search _ _ h.search
    intro d hd
    unfold floorIndex
    omega
  · apply encoded_search _ _ h.general_search
    intro d hd
    unfold ceilingIndex
    omega

theorem all_words (h : EvenBound) :
    EncodedSearch (fun _ => True) WidthPadding.index :=
  encoded_search _ _ (WidthPadding.all_widths h).2
    (fun _ _ => (by decide : 2 ≤ 3).trans (le_max_left ..))

end VASS.Ordinary.Binary
