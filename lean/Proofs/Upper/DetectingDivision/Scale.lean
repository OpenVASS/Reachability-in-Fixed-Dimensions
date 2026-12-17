import Statements.DetectingDivision
import Proofs.Upper.DetectingSchedule.Theorem

/-! Normalize with the larger of the given floor and entrance
mass minus variation. This bounds every reading without any
control on changes outside the current test set. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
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

theorem normalize (hf : Ledger.Floor T x p α) (ha : 0 < α)
    (ht : travel T p ≤ (K:ℝ)*α) (l : ℕ) :
    ∃ β > 0, Ledger.Floor T x p β ∧
      Roof T x p (((l:ℝ)+2)*((K:ℝ)+1)*β) ∧ travel T p ≤ ((l:ℝ)+2)*((K:ℝ)+1)*β := by
  let β := max α (mass T x - travel T p)
  have hα : α ≤ β := le_max_left ..
  have hx : mass T x - travel T p ≤ β := le_max_right ..
  have hβ := ha.trans_le hα
  have ht' := ht.trans (mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg K))
  have hu : β + 2*travel T p ≤ ((l:ℝ)+2)*((K:ℝ)+1)*β := by
    have hl : 0 ≤ (l:ℝ)*((K:ℝ)+1)*β := by positivity
    linarith only [hl,hβ,ht']
  refine ⟨β,hβ,?_,?_,by linarith only [hu,hβ,travel_nonneg T p]⟩
  · intro m hm
    apply max_le (hf _ hm)
    have he := LetterBands.mass_between (x := x) (Finset.Subset.refl T) List.nil_prefix hm
    rw [List.sum_nil,add_zero] at he
    linarith only [he]
  intro m hm
  have he := LetterBands.mass_between (x := x) (Finset.Subset.refl T) hm List.nil_prefix
  rw [List.sum_nil,add_zero] at he
  linarith only [hx,he,hu]

theorem divide (hB : B.Valid d C W U β) (hr : Run G A.start A.word A.finish)
    (hv : Visits G A a b cs) (hp : PoolsAt G A cs) (hn : cs.length ≤ n)
    (he : Ledger.Paid T x (moves cs)) (hf : Ledger.Floor T x (moves cs) β)
    (hu : Roof T x (moves cs) U) (ht : travel T (moves cs) ≤ U) :
    ∃ w : List (View d P), Segment G A T B U β n a b x w ∧
      Preserves (moves cs) (moves (trail w)) := by
  obtain ⟨fs,hfs,hpo,ha,hc,hco,_⟩ := cut_offers G A cs hr hv hp
  have hn' : fs.length ≤ n := by rw [← ha.length];exact hn
  have h := (cut_travel hco T).trans ht
  have hpos := hB.positive (d+1)
  have hd : travel T (moves fs) ≤ ((4*W : ℕ):ℝ)*(B.high (d+1)/4) := by
    push_cast
    linarith only [h.trans hB.cost]
  obtain ⟨qs,hqs,hqo,heq,_,hb,hs⟩ := visit_division G A T fs _ hfs hpo hc (by positivity) hd
  obtain ⟨w,hw,rfl⟩ := view_exists x qs
  refine ⟨w,⟨hqs,hqo,hb.mono hn',hw,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [trail,heq]
    exact paid_coarsen hco he
  · rw [trail,heq]
    exact cut_floor hco hf
  · rw [trail,heq]
    exact cut_roof hco hu
  · rw [trail,heq]
    exact h
  · exact fun Y hY => (hs _ (List.mem_map_of_mem hY)).1
  rw [trail,heq]
  exact hco.preserves

theorem round_pos (d P k : ℕ) : 1 ≤ roundSize d P k := by
  unfold roundSize count Greedy.Marks.step
  exact Nat.pow_pos (Nat.succ_pos _)

theorem band_cost (k g f w : ℕ) :
    ∃ z, ∀ p : RR.Input, 4*RR.bands k g f 0 w p ≤ price z p.L := by
  have hh : Within (RR.family RR.Input.L) (RR.bands k g f 0 w) :=
    (RR.size_bound k g f 0 w).lower fun p => (RR.size_spec k g f 0 w p).2.2.2.1
  exact (Within.const 4).mul hh

theorem valid_cost (hB : B.Valid d C W U β) (hx : 4*W ≤ M) :
    U ≤ (M:ℝ)*(B.high (d+1)/4) := by
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hx) (hB.positive (d+1)).le
  push_cast at h
  linarith only [h,hB.cost]

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
