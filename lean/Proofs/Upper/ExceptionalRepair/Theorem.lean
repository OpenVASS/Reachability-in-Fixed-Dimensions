import Proofs.Upper.ExceptionalRepair.Parts

/-! Scan from left to right, removing a window of earliest
start. With overlaps only the portion still ahead of the
current cut is repaired. A window already passed is skipped. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}
variable {u v : ℕ → ℝ} {E₀ : Finset ℕ} {s : ℝ} {f : ℕ → ℕ}
    {good bad : Finset (Window d)} {w : Window d}
    {i₀ i₁ i₂ j₀ j₁ j₂ c₀ c₁ : ℕ} {u₀ v₀ : List (Stock d)}

theorem sweep (hc : CheapAt c) (hm : Market G A V I D a b) (hp : AtCuts G A a b p)
    (hpay : Ledger.Paid T x p) (ht : T.Nonempty)
    (hgap : 0 < gap V T x) (ha : α ≤ gap V T x) (hε : 0 ≤ ε)
    (hi : i ≤ p.length)
    (hf : ∀ t, i < t → t ≤ p.length → (∀ w ∈ bad, ¬w.contains t) →
      ∀ R ⊆ T, rankOn V R = rankOn V T → α ≤ levelAt R x p t)
    (hv : ∀ w ∈ bad, w.first ≤ w.last ∧ w.last ≤ p.length ∧
      travel Finset.univ (segment p w.first w.last) ≤ ε) :
    OnSegment G A V I T x p a i p.length α (bad.card*ε) ((price c D+3)*bad.card+3) := by
  classical
  induction bad using Finset.strongInductionOn generalizing i with
  | _ bad ih =>
    rcases bad.eq_empty_or_nonempty with h|h
    · subst bad
      simp only [Finset.card_empty,Nat.cast_zero,zero_mul,mul_zero,zero_add]
      exact floor_segment hp hpay ht hi le_rfl (fun t hit hl => hf t hit hl.le (by simp))
    obtain ⟨w,hw,hmin⟩ := bad.exists_min_image Window.first h
    obtain ⟨hfl,hend,hvar⟩ := hv w hw
    have hh (l : ℕ) (hil : i ≤ l) (hl : w.last ≤ l) (hlen : l ≤ p.length) :
        OnSegment G A V I T x p a l p.length α ((bad.erase w).card*ε)
          ((price c D+3)*(bad.erase w).card+3) := by
      apply ih (bad.erase w) (Finset.erase_ssubset hw) hlen _
        (fun z hz => hv z (Finset.mem_of_mem_erase hz))
      intro t ht ht' hout
      apply hf t (hil.trans_lt ht) ht'
      intro z hz hzt
      by_cases he : z = w
      · subst z
        exact ht.not_ge (hzt.2.trans hl)
      exact hout z (Finset.mem_erase.mpr ⟨he,hz⟩) hzt
    rw [← Finset.card_erase_add_one hw,Nat.cast_succ,add_mul,one_mul,Nat.mul_succ]
    rcases le_total w.last i with h|h
    · exact Repairs.relax (hh i le_rfl h hi) (le_add_of_nonneg_right hε) (by omega)
    let j := max i w.first
    have hij : i ≤ j := le_max_left ..
    have hj : j ≤ w.last := max_le h hfl
    have hfirst : OnSegment G A V I T x p a i j α 0 3 := by
      apply floor_segment hp hpay ht hij (hj.trans hend)
      intro t hit htj
      apply hf t hit (htj.le.trans (hj.trans hend))
      intro z hz hzt
      exact htj.not_ge (max_le hit.le ((hmin z hz).trans hzt.1))
    have hex := cheap_segment hc hm hp hpay ht hgap ha hj hend
      ((segment_sub p (le_max_right ..) hj _).trans hvar)
    have htail := hh w.last h le_rfl hend
    have hall := (hfirst.append hex hij hj).append htail h hend
    exact Repairs.relax hall (by linarith) (by omega)

theorem repair_at (hc : CheapAt c) : RepairAt c := by
  intro d P D a b G A V I T x p bad α ε hm hp hpay ht hgap ha hε hf hv
  have h := sweep hc hm hp hpay ht hgap ha hε (Nat.zero_le _)
    (fun t _ h => hf t h) hv
  unfold OnSegment at h
  rw [segment_full,List.take_zero,List.sum_nil,add_zero,Nat.add_zero,hp.length] at h
  exact h

theorem exceptional_repair : ExceptionalRepair := by
  intro h
  obtain ⟨c,hc,_⟩ := priced_portions h
  exact ⟨c,repair_at hc⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
