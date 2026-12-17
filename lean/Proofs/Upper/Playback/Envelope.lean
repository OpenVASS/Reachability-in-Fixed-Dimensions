import Proofs.Upper.Playback.Weight
import Proofs.Upper.Axes.Budget

namespace VASS.Ordinary.Travel.ReturnBits

open Raw.Chain Bounds

variable {d L V M E i j a b k B Z H : ℕ}

def vertices (d : ℕ) := factor d ^ d * store d
def ends (d : ℕ) := factor d ^ d * depth d
def types (d : ℕ) := (vertices d + 4)*d
def pieces (d : ℕ) := (types d+(types d+vertices d+6)*d)+vertices d
def tours (d : ℕ) := (ends d+3)+(vertices d+pieces d)
def budget (d : ℕ) := 1 + vertices d + ends d + pieces d + tours d

theorem Data.lifted (h : Data L V M H) (d : ℕ) :
    Size H (vertices d) (liftSize d L V M) ∧ Size H (ends d) (endSize d L V M) := by
  have ht := h.larger (show H ≤ H*(factor d)^d from
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by unfold factor;omega)))
  have hw := Size.one (show ladder d L V M d ≤ 2^(H*(factor d)^d) from h.ladder_bound d d)
  simp only [Size,vertices,ends,← mul_assoc]
  exact ⟨ht.store_bound hw d,ht.depth_bound hw d⟩

theorem Data.piece (h : Data L V M H) (d : ℕ) :
    Size H (pieces d) (pieceSize d L V M) := by
  have hl := (h.lifted d).1
  have hm := hl.mul h.bound
  have hk := (((h.two.mul hm).add h.one h.large).inc (b := vertices d+4) (by omega)).pow d
  have hb := (((h.two.mul ((hk.add h.one h.large).mul hm)).add h.one h.large).inc
    (b := types d + vertices d + 6) (by unfold types;omega)).pow d
  exact (hk.mul hb).mul hl

theorem Data.tour (h : Data L V M H) (d : ℕ) :
    Size H (tours d) (coverSize d L V M) := by
  obtain ⟨hl,he⟩ := h.lifted d
  exact (((h.two.mul he).add h.one h.large).inc (b := ends d+3) (by omega)).mul
    (hl.mul (h.piece d))

theorem uniform : ∃ c, ∀ d, budget d ≤ elementary c d := by
  have h := elementary_start (id : ℕ → ℕ)
  have hs := (Within.const 1).add ((Within.const 4).mul h)
  have hd := (hs.add (.const 9)).mul (((h.add (.const 3)).pow (h.add (.const 1))).add (.const 1))
  have hf := (hd.add (.const 4)).pow h
  have hv := hf.mul hs
  have he := hf.mul hd
  have ht := (hv.add (.const 4)).mul h
  have hb := (ht.add (((ht.add hv).add (.const 6)).mul h)).add hv
  have hr := (he.add (.const 3)).add (hv.add hb)
  exact ((((Within.const 1).add hv).add he).add hb).add hr

end VASS.Ordinary.Travel.ReturnBits
