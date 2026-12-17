import Proofs.Upper.OrderedRecords.Layers

/-! A light residue class of layers separates the surviving gaps.
Each gap meets at most a layers. -/

namespace VASS.Linear.Records

open Finset
open scoped Classical

variable {V : Type} {l w a n d r t u k c b : ℕ} {X : Records V l}
    {P Q : Finset V} {s z y g : Finset ℕ} {f : ℕ → V → Fin (l+1)} {m : ℕ → ℝ}

theorem light (s : Finset ℕ) (m : ℕ → ℝ) (F : ℕ → ℕ) (ha : 0 < a) :
    ∃ b < a, (a : ℝ) * (∑ t ∈ s with F t % a = b, m t) ≤ ∑ t ∈ s, m t := by
  have h : ∑ b ∈ range a, ((a : ℝ) * ∑ t ∈ s with F t % a = b, m t)
      ≤ ∑ _b ∈ range a, (∑ t ∈ s, m t) := by
    rw [← mul_sum,sum_fiberwise_of_maps_to (g := fun t => F t % a)
      (fun t _ => mem_range.mpr (Nat.mod_lt _ ha)),sum_const,card_range,nsmul_eq_mul]
  obtain ⟨b,hb,e⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr ha.ne') h
  exact ⟨b,mem_range.mp hb,e⟩

def gap (a b n : ℕ) := (n + (a-b)) / a

theorem gap_close (hb : b < a) (h : r ≤ t) (h' : t ≤ r+1) (ht : t % a ≠ b) :
    gap a b r = gap a b t := by
  rcases h.eq_or_lt with he|he
  · rw [he]
  have e : t = r+1 := by omega
  have hd : ¬a ∣ t + (a-b) := by
    intro hd
    apply ht
    rw [← Nat.add_mod_right t a,show t + a = t + (a-b) + b by omega,Nat.add_mod,
      Nat.dvd_iff_mod_eq_zero.mp hd,zero_add,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hb]
  unfold gap
  rw [show t + (a-b) = r + (a-b) + 1 by omega] at hd ⊢
  rw [Nat.succ_div,if_neg hd,Nat.add_zero]

theorem gap_size (b : ℕ) (ha : 0 < a)
    (h : ∀ n ∈ s, gap a b n = k) : s.card ≤ a := by
  rw [← card_range a]
  apply card_le_card_of_injOn (fun n => (n + (a-b)) % a)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ ha)
  · intro t ht u hu he
    have et := Nat.div_add_mod (t + (a-b)) a
    have eu := Nat.div_add_mod (u + (a-b)) a
    have e : (t + (a-b)) / a = (u + (a-b)) / a := (h t ht).trans (h u hu).symm
    dsimp at he
    rw [e,he] at et
    omega

theorem partition (X : Records V l) (P : Finset V) (s : Finset ℕ) (m : ℕ → ℝ)
    (ha : 0 < a) :
    ∃ z ⊆ s, (a : ℝ) * (∑ t ∈ s \ z, m t) ≤ ∑ t ∈ s, m t ∧
      ∃ C : ℕ → ℕ, (∀ i j, i < j →
        X.Separated P (z.filter fun t => C t = i) (z.filter fun t => C t = j)) ∧
        ∀ i, ((z.filter fun t => C t = i).image (X.layer P)).card ≤ a := by
  obtain ⟨b,hb,e⟩ := light s m (X.layer P) ha
  let z := s.filter fun t => X.layer P t % a ≠ b
  let C := fun t => gap a b (X.layer P t)
  have hz : s \ z = s.filter fun t => X.layer P t % a = b := by
    ext t
    simp only [z,mem_sdiff,mem_filter]
    tauto
  refine ⟨z,filter_subset ..,hz ▸ e,C,?_,?_⟩
  · intro i j hij
    have ht : ∀ r ∈ z.filter (fun t => C t = i), ∀ t ∈ z.filter (fun t => C t = j), r < t := by
      intro r hr t ht
      have hlt : C r < C t := by rwa [(mem_filter.mp hr).2,(mem_filter.mp ht).2]
      exact lt_of_not_ge fun h => hlt.not_ge
        (Nat.div_le_div_right (Nat.add_le_add_right (X.layer_mono P h) _))
    refine ⟨ht,?_⟩
    intro r hr t ht' v hv hv'
    by_contra hp
    have hrt := (ht r hr t ht').le
    have hte : X.layer P t % a ≠ b := (mem_filter.mp (mem_filter.mp ht').1).2
    have e' : C r = C t :=
      gap_close hb (X.layer_mono P hrt) (layer_close hrt hv hv' hp) hte
    rw [(mem_filter.mp hr).2,(mem_filter.mp ht').2] at e'
    exact hij.ne e'
  · intro i
    refine gap_size (k := i) b ha ?_
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    exact (mem_filter.mp ht).2

end VASS.Linear.Records
