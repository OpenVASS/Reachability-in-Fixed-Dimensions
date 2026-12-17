import Proofs.Upper.RankTwoHeight.Line

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : ℕ → Space d} {i j k : Fin d}

namespace Heights

variable {f : Price d} {z : Stock d} {X Y Z : Stocking d}
variable {s : ℕ → Config d}

/-- We keep only the control and the projected nonnegative readings. -/
structure Stream (H : ℕ → Space d) (s : ℕ → Config d) (V n : ℕ) : Prop where
  step : ∀ a < n, ∀ i, (s (a+1)).stock i ≤ (s a).stock i + V
  space : ∀ a b, a < b → b ≤ n → (s a).pc = (s b).pc →
    liftMark (s b).stock - liftMark (s a).stock ∈ H (s a).pc
  free : ∀ a b, a < b → b ≤ n → (s a).pc = (s b).pc →
    (∀ i, (s a).stock i ≤ (s b).stock i) → ∀ i, (s a).stock i = (s b).stock i

def Initial (s : ℕ → Config d) (B n : ℕ) :=
  ∀ a ≤ n, ∃ b ≤ a, (s b).pc = (s a).pc ∧ Linear.Bounded B (s b).stock

def High (s : ℕ → Config d) (N a : ℕ) (i : Fin d) :=
  N < (s a).stock i ∧ ∀ b < a, ∀ k, (s b).stock k < (s a).stock i

def Fallen (H : Space d) (s : ℕ → Config d) (B a : ℕ) (j : Fin d) :=
  Level H B (s a).stock ∧ (s a).stock j ≤ B ∧ Active H (Visits.unitRow j)

theorem label (hs : Stream H s V n) (hb : Initial s B n) (ha : a ≤ n)
    (h : High s (factor d M * B) a i) : ∃ j, Fallen (H (s a).pc) s B a j := by
  obtain ⟨b,hb,hp,hx⟩ := hb a ha
  have hg : B < (s a).stock i :=
    (Nat.le_mul_of_pos_left B (by simp [factor])).trans_lt h.1
  have hl : b < a := lt_of_le_of_ne hb (by rintro rfl;exact hg.not_ge (hx i))
  have hm := hs.space b a hl ha hp
  rw [hp] at hm
  have hn : ¬∀ j, (s b).stock j ≤ (s a).stock j := fun ht =>
    (h.2 b hl i).ne (hs.free b a hl ha hp ht i)
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  refine ⟨j,⟨liftMark (s b).stock,?_,hm⟩,hj.le.trans (hx j),_,hm,?_⟩
  · intro k
    rw [liftMark,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hx k
  · rw [Visits.eval_unit,Pi.sub_apply,sub_ne_zero]
    exact (show ((s a).stock j : ℝ) < (s b).stock j by exact_mod_cast hj).ne

theorem different (hr : ∀ p, dimension (H p) ≤ 2) (hm : ∀ p, SmallSpace (H p) M)
    (hs : Stream H s V n) (hab : a < b) (hb : b ≤ n)
    (ha : High s (factor d M * B) a i) (hc : High s (factor d M * B) b i)
    (hj : Fallen (H (s a).pc) s B a j) (hp : (s a).pc = (s b).pc)
    (he : (s a).stock j = (s b).stock j) : False := by
  have hu := hc.2 a hab i
  have hn : ¬∀ k, (s a).stock k ≤ (s b).stock k := fun ht =>
    hu.ne (hs.free a b hab hb hp ht i)
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  have hz : liftMark (s b).stock - liftMark (s a).stock ∈ wall (H (s a).pc) (Visits.unitRow j) :=
    mem_wall.mpr ⟨hs.space a b hab hb hp,by simp [Visits.eval_unit,liftMark,he]⟩
  apply ha.1.not_ge (capped (hm _) _ hj.1 hj.2.1)
  apply opposite (k := k) (hr _) hj.2.2 hz
  · rw [Pi.sub_apply,sub_pos];exact (show ((s a).stock i : ℝ) < (s b).stock i
      by exact_mod_cast hu)
  · rw [Pi.sub_apply,sub_neg];exact (show ((s b).stock k : ℝ) < (s a).stock k
      by exact_mod_cast hk)

end Heights
end VASS.Ordinary.Raw.Terminal
