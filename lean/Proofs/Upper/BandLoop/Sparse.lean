import Proofs.Upper.BandLoop.Sizes

/-! Each guard at one cut belongs to at most one open band. Charge
all failures there to distinct physical coordinates, then sum first
over the edges and then over the original return slots. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Shorten
open scoped Classical

variable {d k i j h t p q r L M R B H m n P N C l s x y α β : ℕ}
    {S : Finset (Fin d)} {E : Band} {u : Row d} {w : List (Arc d)} {Z : ℕ → Band}
    {I K U : Type} {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U}

theorem failed_cut (hz : ∀ s t, s < t → (Z s).top ≤ (Z t).low)
    (S : Finset (Fin d)) (u : Row d) (n : ℕ) :
    (∑ t ∈ range n, if (Z t).clear S u then 0 else 1) ≤ d := by
  let F := (range n).filter fun t => ¬ (Z t).clear S u
  have hf : ∀ t : F, ∃ i : Fin d, ((Z t).low:ℤ) < u i ∧ u i < (Z t).top := by
    intro t
    have he := (mem_filter.mp t.property).2
    unfold Band.clear at he
    push Not at he
    obtain ⟨i,-,h₁,h₂⟩ := he
    exact ⟨i,h₁,h₂⟩
  choose i hi using hf
  have hd : ∀ s t : F, s.val < t.val → i s ≠ i t := by
    intro s t ht he
    have h := (hi s).2
    rw [he] at h
    have h' := (hi t).1
    have := hz _ _ ht
    omega
  have hin : Function.Injective i := by
    intro s t he
    exact Subtype.ext (le_antisymm (le_of_not_gt fun h => hd t s h he.symm)
      (le_of_not_gt fun h => hd s t h he))
  have h := Fintype.card_le_of_injective i hin
  rw [Fintype.card_coe,Fintype.card_fin] at h
  have heq : (∑ t ∈ range n, if (Z t).clear S u then 0 else 1) = F.card := by
    calc
      _ = ∑ _t ∈ F, (1:ℕ) := by
        simp only [F,sum_filter,ite_not]
      _ = _ := by simp
  exact heq.le.trans h

theorem failed_word (hz : ∀ s t, s < t → (Z s).top ≤ (Z t).low)
    (S : Finset (Fin d)) (u : Row d) (w : List (Arc d)) (n : ℕ) :
    (∑ t ∈ range n, missed ((Z t).clear S) u w) ≤ d*w.length := by
  induction w generalizing u with
  | nil => simp [missed]
  | cons a w ih =>
    simp only [missed,sum_add_distrib,List.length_cons,Nat.mul_succ]
    rw [Nat.add_comm _ d]
    exact Nat.add_le_add (failed_cut hz S u n) (ih _)

theorem failed_total [Fintype K] (hz : ∀ s t, s < t → (Z s).top ≤ (Z t).low)
    (D : K → Shorten.Slot d I) (W : Inventory d K U) (n : ℕ) :
    (∑ t ∈ range n, failures (Z t) D W) ≤ d*W.amount := by
  unfold failures Inventory.amount
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun a _ =>
    failed_word hz (D a).guard (initial (D a)) (W.word a) n)).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)

theorem sparse [Fintype K] (i j C : ℕ) (hl : 1 ≤ L)
    (D : K → Shorten.Slot d I) (W : Inventory d K U) :
    ∃ t < rounds d i j C L, (series d i j C L t).scale *
      failures (series d i j C L t) D W ≤ W.amount := by
  let n := rounds d i j C L
  let s := precision d i j C L
  let Z := series d i j C L
  have hn : 0 < n := Nat.mul_pos (Nat.succ_pos _) (precision_pos ..)
  have hs := failed_total (Z := Z) (fun _ _ => separation d i j C hl) D W n
  by_contra! h
  have hlt : (∑ _t ∈ range n, W.amount) < ∑ t ∈ range n, s * failures (Z t) D W := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne')
    intro t ht
    simpa only [scale_eq] using h t (mem_range.mp ht)
  rw [sum_const,card_range,smul_eq_mul,← mul_sum] at hlt
  have hh := hlt.trans_le (Nat.mul_le_mul_left _ hs)
  change (d+1)*s*W.amount < s*(d*W.amount) at hh
  rw [Nat.mul_comm (d+1),Nat.mul_assoc,Nat.succ_mul] at hh
  exact hh.not_ge (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

end VASS.Ordinary.Travel.Pricing.Tiles
