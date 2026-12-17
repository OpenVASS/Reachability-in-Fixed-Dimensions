import Statements.ReadingBlock
import Proofs.Upper.ReadingSections.Bound
import Proofs.Upper.PaidSections.Theorem
import Proofs.Upper.PaidSections.Pool

/-! Fix the face width before any subdivisions. Complete sections with the resulting readings supply actual replacements of the initial visits. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

theorem Trial.whole {γ τ : ℝ} (h : Trial G C H T S J a b i j k x cs ds es vs Ω β γ τ) :
    Visits G C a b (cs++ds++es++vs) :=
  ((h.before.append h.supply).append h.payment).append h.last

theorem Trial.used {γ τ : ℝ} (h : Trial G C H T S J a b i j k x cs ds es vs Ω β γ τ) :
    Uses Visit.letter Ω (cs++ds++es) :=
  fun _ hu => h.uses _ (List.mem_append_left _ hu)

def sectionWidth (d P L M K z c l : ℕ) :=
  let n := 2*(L+1)
  let B := elementary l (d+n+columnBound d P)
  let F := smallFee d n K (elementary c (d+n+columnBound d P))
  faceSize d (floorFactor z d L) M (peakFactor B F) (totalFee d K n F)

theorem trial_scale : ∃ z c l, ∀ {d P L M K : ℕ} (G : List (Arc d)) (C : Chunk d)
    (H : Space d) (T : Finset (Fin d)) (A : ℝ),
    let b := sectionWidth d P L M K z c l
    cycleSpace G ≤ H → SmallSpace H L → 1 ≤ K → (∀ J, PhysicalRetention G C P J K) →
    0 ≤ A → 1 ≤ b ∧ ∃ s, Monotone s ∧ s 0 = A / b ∧ OnTrial P G C H T L M A s := by
  obtain ⟨z,hz⟩ := section_bound
  obtain ⟨c,l,hc⟩ := paid_sections
  refine ⟨z,c,l,?_⟩
  intro d P L M K G C H T A b hg hs hk hret ha
  let n := 2*(L+1)
  let B := elementary l (d+n+columnBound d P)
  let F := smallFee d n K (elementary c (d+n+columnBound d P))
  have hD : 1 ≤ floorFactor z d L := by unfold floorFactor; omega
  obtain ⟨hb,ht⟩ := reading_scale d _ M (peakFactor B F) (totalFee d K n F) hD
  obtain ⟨α,s,hα⟩ := ht A ha
  refine ⟨hb,s,hα.increasing,hα.first,?_⟩
  intro a b' i j k x cs ds es vs Ω S J h u hh hY hp ht'
  have hq := hz (K:=K) (n:=n) (M:=M) (B:=B) (F:=F) G C H T S J x (cs++ds++es)
    vs A α s hg hs ht'.whole hY hp hα hh ht'.left ht'.right ht'.high
  have hγ := hα.increasing (Nat.zero_le h)
  have h₁ : Uses Visit.letter Ω (cs++ds) := fun _ hv => ht'.used _ (List.mem_append_left _ hv)
  have h₂ : Uses Visit.letter Ω vs := fun _ hv => ht'.uses _ (List.mem_append_right _ hv)
  have hlow : Ceiling J x (cs++ds++es) (s h) :=
    fun _ hw => ht'.low _ (List.prefix_append_of_prefix hw)
  exact hc (n:=n) G C T S J x cs ds es vs Ω (s h) α hk (hret S) ht'.subset ht'.left.subset
    ht'.before ht'.supply ht'.payment ht'.last hY.length hp h₁ h₂ ht'.complete ht'.full
    hα.nonneg hα.small (hα.feasible h) hlow (ht'.left.low.trans hγ)
    (ht'.right.low.trans hγ) hq.room hq.peaks

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
