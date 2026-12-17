import Proofs.Upper.Annihilator.Panel

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Finset

noncomputable section

variable {d l r D L B M S P R W Q T c p q : ℕ} {G : List (Arc d)} {J U : Finset (Fin d)}
  {A : Spine d l r} {x y u v : Stocking d} {f : ℕ → Row d} {E F : End d}

namespace Panel

variable {I : Panel d l r} {Z : Fin d → Row d}

def plain (J : Finset (Fin d)) (D : ℕ) (E : End d) : SideData d where
  Y := Unit
  U := Empty
  finY := inferInstance
  finU := inferInstance
  mark := J \ E.small
  add i _ := gainColumn D E i
  test := Empty.elim
  old := 0

theorem plain_shift (y : Unit → ℝ) :
    (plain J D E).shift y = y () • liftRow (gainColumn D E) := by
  funext i
  simp [SideData.shift,Visits.project,plain,evaluate,liftRow,mul_comm]

theorem plain_space {H : Submodule ℝ (Stock d)} (hg : CoversClosed G H)
    (h : FixedInput G J p L B D x E) (y : Unit → ℝ) :
    (plain J D E).shift y ∈ H := by
  have he : liftRow (gainColumn D E) = (D : ℝ) • liftRow (effect E.gain) := by
    ext i
    simp [gainColumn,liftRow]
  rw [plain_shift,he]
  exact H.smul_mem _ (H.smul_mem _ (hg _ _ h.setup.gain))

theorem plain_init {H : Submodule ℝ (Stock d)} (hg : CoversClosed G H) (hv : Supported J H)
    (hd : 0 < D) (h : FixedInput G J p L B D x E) :
    (plain J D E).Initialize J := by
  intro a ha
  have he (i) (hi : i ∉ J) : effect E.gain i = 0 := by
    exact Int.cast_eq_zero.mp (hv _ (hg _ _ h.setup.gain) i hi)
  obtain ⟨r,hr,ht⟩ := (fixed_use G J p L B D x E hd h).1 he a ha
  refine ⟨fun _ => r,⟨?_,(fun j => nomatch j)⟩,?_⟩
  · rintro (i|_)
    · exact ha.1 i
    · exact hr.le
  · rw [SideData.shifted,plain_shift]
    exact ht

theorem plain_add (h : FixedInput G J p L B D x E)
    (hd : D ≤ 2^M) (hb : B ≤ 2^M) (hl : L ≤ 2^M) :
    Fits (2^(room M)) (plain J D E).add := by
  intro i j
  apply ((h.size i).trans (Nat.mul_le_mul hd (Nat.mul_le_mul hb hl))).trans
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  exact (show M+(M+M) ≤ 3*M+1 by omega).trans ample

theorem plain_use {X : Type} [Fintype X] {h : X → ℕ} {z : Stocking d}
    (hp : FixedInput G J p L B D x E) (hd : 0 < D) (hb : B ≤ 2^M) (hl : L ≤ 2^M)
    (hs : 2^M ≤ S) (hh : (∑ i, h i) ≤ S) (hu : Allows M D x u)
    (hsol : Solved (plain J D E) h T Q u z) :
    ∃ a n, FixedEnd G J D S Q T p u z E a n := by
  obtain ⟨e,a,_,hbase,hz⟩ := hsol
  refine ⟨a,h (e ()),(fixed_use G J p L B D x E hd hp).2 S Q T _ u a z (hb.trans hs)
    ((single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ (e ()))).trans hh)
    (fun i _ => hu.access hb hl i)
    (fun i hi hi' => hz.marked i (mem_sdiff.mpr ⟨hi,hi'⟩)) hbase ?_⟩
  intro i
  have he := hz.final i
  simpa [plain,Linear.read,mul_comm] using he

end Panel
end
end VASS.Ordinary.Raw.Terminal
