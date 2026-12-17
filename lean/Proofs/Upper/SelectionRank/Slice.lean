import Proofs.Upper.RankTwoHeight.Theorem
import Proofs.Upper.Normals.Eliminate

namespace VASS.Ordinary.Raw.Terminal.Heights

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r X : ℕ} {H : ℕ → Space d} {s : ℕ → Config d}

abbrev Slice (d B : ℕ) := Option (Fin d × Fin (B+1))

noncomputable def firstAt (s : ℕ → Config d) (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ a, (s a).pc = p then Nat.find h else 0

theorem firstAt_spec (s : ℕ → Config d) (a : ℕ) :
    firstAt s (s a).pc ≤ a ∧ (s (firstAt s (s a).pc)).pc = (s a).pc := by
  have he : ∃ b, (s b).pc = (s a).pc := ⟨a,rfl⟩
  unfold firstAt
  rw [dif_pos he]
  exact ⟨Nat.find_min' he rfl,Nat.find_spec he⟩

def Slice.Holds (H : ℕ → Space d) (s : ℕ → Config d) (a : ℕ) : Slice d B → Prop
  | none => (s a).stock = (s (firstAt s (s a).pc)).stock
  | some (j,z) => Active (H (s a).pc) (Visits.unitRow j) ∧ (s a).stock j = z.val

theorem slice_exists (hs : Stream H s V n)
    (hb : ∀ a ≤ n, Linear.Bounded B (s (firstAt s (s a).pc)).stock) (ha : a ≤ n) :
    ∃ t : Slice d B, Slice.Holds H s a t := by
  let b := firstAt s (s a).pc
  obtain ⟨hl,hp⟩ := firstAt_spec s a
  change b ≤ a at hl
  change (s b).pc = _ at hp
  by_cases he : (s a).stock = (s b).stock
  · exact ⟨none,he⟩
  have hlt : b < a := lt_of_le_of_ne hl (fun h => he (by rw [h]))
  have hn : ¬∀ i, (s b).stock i ≤ (s a).stock i :=
    fun ht => he (funext (hs.free b a hlt ha hp ht)).symm
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  have hm := hs.space b a hlt ha hp
  rw [hp] at hm
  refine ⟨some (j,⟨_,Nat.lt_succ_of_le (hj.le.trans (hb a ha j))⟩),⟨_,hm,?_⟩,rfl⟩
  rw [Visits.eval_unit,Pi.sub_apply,sub_ne_zero]
  exact (show ((s a).stock j : ℝ) < (s b).stock j by exact_mod_cast hj).ne

open scoped Classical in
noncomputable def sliceSpace (H : ℕ → Space d) (p : ℕ) : Slice d B → Space d
  | none => ⊥
  | some (j,_) => if Active (H p) (Visits.unitRow j) then wall (H p) (Visits.unitRow j)
    else ⊥

theorem small_bot : SmallSpace (⊥ : Space d) M :=
  ⟨∅,by simp,by simp⟩

theorem sliceSpace_rank (hr : ∀ p, dimension (H p) ≤ r+1)
    (hm : ∀ p, SmallSpace (H p) M) (p : ℕ) (t : Slice d B) :
    dimension (sliceSpace H p t) ≤ r ∧
      SmallSpace (sliceSpace H p t) (generatorSize d M 1) := by
  have h₀ : dimension (⊥ : Space d) = 0 := by simp [dimension]
  cases t with
  | none => exact ⟨h₀.le.trans (Nat.zero_le r),small_bot⟩
  | some t =>
    rcases t with ⟨j,z⟩
    simp only [sliceSpace]
    split
    next h =>
      exact ⟨Nat.le_of_lt_succ ((dim_lt h.wall_lt).trans_le (hr p)),
        wall_generators _ _ _ _ (hm p) h (by
          intro k
          by_cases he : k = j <;> simp [Visits.unitRow,he])⟩
    next => exact ⟨h₀.le.trans (Nat.zero_le r),small_bot⟩

theorem sliceSpace_mem (hs : Stream H s V n) (hab : a < b) (hb : b ≤ n)
    (hp : (s a).pc = (s b).pc) {t : Slice d B}
    (ha : Slice.Holds H s a t) (hb' : Slice.Holds H s b t) :
    liftMark (s b).stock - liftMark (s a).stock ∈ sliceSpace H (s a).pc t := by
  cases t with
  | none =>
    simp only [Slice.Holds] at ha hb'
    rw [ha,hb',hp,sub_self]
    exact Submodule.zero_mem _
  | some t =>
    rcases t with ⟨j,z⟩
    simp only [Slice.Holds] at ha hb'
    rw [sliceSpace,if_pos ha.1]
    exact mem_wall.mpr ⟨hs.space a b hab hb hp,by
      simp [Visits.eval_unit,liftMark,ha.2,hb'.2]⟩

end VASS.Ordinary.Raw.Terminal.Heights
