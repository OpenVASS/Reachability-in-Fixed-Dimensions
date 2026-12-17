import Statements.Correction
import Proofs.Upper.Farkas.Dual
import Proofs.Upper.Gains.Inventory

/-! Nonnegative combinations of simple cycles in any prescribed
direction. The control graph need not be strongly connected for this
alternative. -/

namespace VASS.Ordinary

variable {d : ℕ} {G : List (Arc d)} {b f : Row d}

theorem Realizes.excludes {cs : List (List (Arc d))} {t : ℕ} (h : Realizes G b cs t) :
    ¬ ∃ f, Separating G b f := by
  rintro ⟨f,hf,hn⟩
  have he : cost f cs.flatten = t * pairing f b := by
    unfold cost pairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h.2.2 i]
    ring
  have hp := hn.list cs h.2.1
  rw [he] at hp
  exact (mul_neg_of_pos_of_neg (by exact_mod_cast h.1 : (0 : ℤ) < t) hf).not_ge hp

theorem Separating.nonzero (h : Separating G b f) : ∃ i, f i ≠ 0 := by
  by_contra! he
  have h₀ := h.1
  simp [pairing,he] at h₀

theorem Separating.priced (h : Separating G b f) : Priced G :=
  ⟨f,h.nonzero,h.2⟩

theorem pairing_neg (f a : Row d) : pairing (fun i => -f i) a = -pairing f a := by
  simp [pairing,Finset.sum_neg_distrib]

namespace Correction

def magnitude (s : ℕ) := s*2^s+s+1
def coeff (s : ℕ) := Linear.box (Price.count s+1) s (magnitude s)
def length (s : ℕ) := Price.count s * coeff s * s
def price (s : ℕ) := Linear.box (2*s+(Price.count s+1)) (Price.count s+1) (magnitude s)

theorem quantitative (A : Instance d) (B : ℕ) (b : Row d)
    (hb : ∀ i, (b i).natAbs ≤ B) :
    let s := A.size+B
    (∃ cs t, Realizes A.graph b cs t ∧ cs.flatten.length ≤ length s ∧ t ≤ coeff s) ∨
      (∃ f, Separating A.graph b f ∧ ∀ i, (f i).natAbs ≤ price s) := by
  intro s
  obtain ⟨L,hl,he⟩ := cycle_list A.graph
  let R := fun (j : Fin L.length) => effect (L.get j)
  have hs (j) := (he _).mp (L.get_mem j)
  have hz : A.size ≤ s := Nat.le_add_right _ _
  have hd : d ≤ s := A.width_le.trans hz
  have hg := A.count_le.trans hz
  have hf : Linear.Fits (magnitude s) R := by
    intro j i
    exact (A.cycle_bound (hs j) i).trans ((Nat.mul_le_mul hz
      (Nat.pow_le_pow_right (by decide) hz)).trans
        ((Nat.le_add_right _ s).trans (Nat.le_succ _)))
  have hm : L.length ≤ Price.count s := hl.trans
    ((Nat.pow_le_pow_left (Nat.succ_le_succ hg) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hg))
  have h₀ (i) : (b i).natAbs ≤ magnitude s :=
    (hb i).trans ((show B ≤ s from Nat.le_add_left _ _).trans
      ((Nat.le_add_left _ _).trans (Nat.le_succ _)))
  rcases Linear.farkas_bound _ R b (Nat.succ_pos _) hf h₀ with ⟨x,t,hx,hc,ht⟩|⟨f,hf',hc⟩
  · rw [Fintype.card_fin,Fintype.card_fin] at hc ht
    have hm' : Linear.box (L.length+1) d (magnitude s) ≤ coeff s :=
      Linear.box_mono (Nat.succ_le_succ hm) hd le_rfl
    left
    refine ⟨Gain.inventory L.get x,t,⟨hx.1,?_,?_⟩,
      (Gain.total (hc.mono hm') hs).trans (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ hm) hg),ht.trans hm'⟩
    · intro c hc'
      obtain ⟨j,rfl⟩ := Gain.member hc'
      exact hs j
    · intro i
      exact (Gain.read_inventory false L.get x i).trans (hx.2 i)
  · rw [Fintype.card_fin,Fintype.card_fin] at hc
    right
    refine ⟨fun i => -f i,⟨?_,?_⟩,fun i => ?_⟩
    · rw [pairing_neg]
      exact neg_lt_zero.mpr hf'.1
    · intro w hw
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((he w).mpr hw)
      rw [cost,pairing_neg]
      exact neg_nonneg.mpr (hf'.2 j)
    · rw [Int.natAbs_neg]
      exact (hc i).trans (Linear.box_mono (Nat.add_le_add (Nat.mul_le_mul_left 2 hd)
        (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm) le_rfl)

end Correction
end VASS.Ordinary
