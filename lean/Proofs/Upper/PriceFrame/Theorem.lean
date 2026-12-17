import Proofs.Upper.PriceFrame.Create

namespace VASS.Linear

open Matrix Finset

variable {I : Type} {B n M : ℕ} {v s : I → ℤ} {g f : I → I → ℤ}
  {x y h : I → ℝ} {P : (I → ℤ) → Prop} {r : ℝ}

variable [Fintype I] {F G H : Frame I}

namespace Frame

theorem pairing (g : I → I → ℤ) (x y : I → ℝ)
    (he : ∀ i, evaluate (fun j => g j i) y = h i) :
    h ⬝ᵥ x = ∑ i, y i * evaluate (g i) x := by
  rw [Tree.interchange]
  exact sum_congr rfl fun i _ => congrArg (· * x i) (he i).symm

theorem Valid.orthogonal (hf : F.Valid B) (hh : F.annihilates h) (hv : F.contains v) :
    evaluate v h = 0 := by
  obtain ⟨y,hy⟩ := hf.dual h hh
  change liftVec v ⬝ᵥ h = 0
  rw [dotProduct_comm,pairing _ _ _ hy]
  exact sum_eq_zero fun i _ => by rw [dot_lift,hv,Int.cast_zero,mul_zero]

theorem smaller.annihilates (hg : G.Valid B) (hs : F.smaller G) (hh : G.annihilates h) :
    F.annihilates h := fun i => hg.orthogonal hh (hs i)

theorem smaller.trans (hg : G.Valid B) (hf : F.smaller G) (hh : G.smaller H) :
    F.smaller H := by
  intro i j
  have hu : G.annihilates (liftVec (H.eqs j)) :=
    fun k => by rw [dot_lift,dot_flip,hh k j,Int.cast_zero]
  have hz := hg.orthogonal hu (hf i)
  rw [dot_lift,dot_flip] at hz
  exact_mod_cast hz

theorem Valid.mono (hf : F.Valid B) (hb : B ≤ M) : F.Valid M :=
  ⟨fun i j => (hf.generators i j).trans hb,fun i j => (hf.equations i j).trans hb,
    hf.member,hf.dual⟩

theorem error_nonneg (F : Frame I) (x : I → ℝ) : 0 ≤ F.error x :=
  sum_nonneg fun _ _ => abs_nonneg _

def full (I : Type) [DecidableEq I] : Frame I := ⟨fun i => Pi.single i 1,fun _ _ => 0⟩

theorem full_valid [DecidableEq I] (hb : 1 ≤ B) : (full I).Valid B where
  generators i j := by
    simp only [full,Pi.single_apply]
    split <;> simp [hb]
  equations i j := by simp [full]
  member i j := by simp [full,dot]
  dual h hh := by
    refine ⟨0,fun i => ?_⟩
    have e := hh i
    simpa [full,evaluate,Pi.single_apply,ite_mul,eq_comm] using e

theorem full_error [DecidableEq I] (x : I → ℝ) : (full I).error x = 0 := by
  simp [error,full,evaluate]

end Frame

theorem frame_bound : FrameBound := by
  intro I iI n B F h x r hn hf hh hr hb
  obtain ⟨q,hq⟩ := hf.dual h hh
  have fits : Fits B (Tree.transpose F.eqs) := fun i j => hf.equations j i
  have small (i) : |evaluate (Tree.transpose F.eqs i) q| ≤ r := (congrArg abs (hq i)).le.trans (hb i)
  obtain ⟨y,hy,hs⟩ := Tree.symmetric (Tree.flat n hn univ) fits
    (fun _ i hi => False.elim (hi (mem_univ i))) hr small
  rw [Frame.pairing F.eqs x y (fun i => (hy i).trans (hq i)),Frame.error,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hs i) (abs_nonneg _)

end VASS.Linear
