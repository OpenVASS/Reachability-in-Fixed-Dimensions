import Statements.TapeFit
import Proofs.Upper.FreeTape.Theorem
import Proofs.Upper.LineChart.Build

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q n b t r L H M N K T W : ℕ} {G E w u : List (Arc d)}
    {x y : Config d} {π : Price d} {i j k l : Fin d} {σ : ℤ} {C : Chart d}
    {A : Tape d} {F : Frame} {m : ℕ → ℕ} {v : Key → ℕ}
    {X Y : Stocking d} {P : Packet}

def flow (A : Tape d) (m : ℕ → ℕ) (t : ℕ) (l : Fin d) :=
  score (fun j => A.step j l) m t

def gainAt (A : Tape d) (k : Fin d) (σ : ℤ) (t : ℕ) := σ*A.step t k

def slope (C : Chart d) (σ : ℤ) (l : Fin d) := C.direction l*σ

theorem fixed_bound (h : A.Valid G π i j p q L x y) (ht : t ≤ A.length) (l : Fin d) :
    (A.fixed t l).natAbs ≤ A.length*L := by
  have hh : (A.fixed t l).natAbs ≤ t*L := by
    induction t with
    | zero => simp [fixed]
    | succ t ih =>
      rw [fixed,sum_range_succ,Nat.succ_mul]
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (ih (by omega)) (h.literals t ht l))
  exact hh.trans (Nat.mul_le_mul_right _ ht)

theorem amount (h : A.Valid G π i j p q L x y) (ht : t ≤ A.length) (m : ℕ → ℕ) :
    A.flow m t i = (p : ℤ)*score A.sign m t ∧
    A.flow m t j = -(q : ℤ)*score A.sign m t := by
  unfold flow score
  constructor <;> rw [mul_sum] <;> apply sum_congr rfl <;> intro b hb <;> dsimp only
  · rw [h.first _ ((mem_range.mp hb).trans_le ht)];ring
  · rw [h.second _ ((mem_range.mp hb).trans_le ht)];ring

theorem reward (A : Tape d) (m : ℕ → ℕ) (t : ℕ) (k : Fin d) (σ : ℤ) :
    score (A.gainAt k σ) m t = σ*A.flow m t k := by
  unfold flow score
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [gainAt];ring

theorem against (h : A.Valid G π i j p q L x y) (hc : C.Valid G π i k L)
    (hσ : σ.natAbs = 1) (ht : t < A.length) (l : Fin d) :
    C.direction k*A.step t l =
      slope C σ l*A.gainAt k σ t + (C.stride l*p)*A.sign t := by
  obtain ⟨b,u,hw,he⟩ := h.free t ht
  have hh := hc.closed (hw.mono (π.free_subset G)) l
  rw [Price.free_cost hw,sub_self,mul_zero,add_zero,he,h.first _ ht] at hh
  rw [hh,slope,gainAt]
  rcases show σ = 1 ∨ σ = -1 by omega with rfl|rfl <;> ring

theorem pricing (h : A.Valid G π i j p q L x y) (hc : C.Valid G π i k L)
    (hσ : σ.natAbs = 1) (ht : t ≤ A.length) (l : Fin d) (m : ℕ → ℕ) :
    C.direction k*A.flow m t l =
      slope C σ l*score (A.gainAt k σ) m t + (C.stride l*p)*score A.sign m t := by
  unfold flow score
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  rw [mul_left_comm,against h hc hσ ((mem_range.mp hb).trans_le ht)]
  ring

end VASS.Ordinary.Raw.Reward.Layers.Tape
