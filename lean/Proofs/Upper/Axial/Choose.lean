import Proofs.Upper.Axial.Kernel
import Proofs.Upper.Box.Capacity
import Proofs.Upper.Blocks.Circulations

namespace VASS.Ordinary.Raw.Price

variable {d p q : ℕ} {π : Raw.Price d} {G w : List (Arc d)}

theorem Proper.walk (h : π.Proper G) (hw : Walk G p w q) :
    π.potential q ≤ cost π.row w + π.potential p := by
  induction hw with
  | nil => simp
  | cons ha _ ih =>
    have := h.1 _ ha
    unfold fee at this
    rw [cost_cons]
    omega

theorem Proper.cycles (h : π.Proper G) : CycleNonnegative G π.row := by
  intro c hc
  obtain ⟨_,hw⟩ := hc.1
  have := h.walk hw
  omega

end VASS.Ordinary.Raw.Price

namespace VASS.Ordinary.Raw.Axis

open Linear Linear.Grouping Linear.Ordered
variable {d L M N B D E R p q : ℕ}
    {G H w u v : List (Arc d)} {i j k l : Fin d}
    {π : Raw.Price d} {a b x y z f : Row d} {A : Axis d}

def rawSize (L : ℕ) := L*(L*(L*L))
def firstSize (L : ℕ) := rawSize L*(L*L)+rawSize L*(L*L)

theorem cost_small (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hf : ∀ j, (f j).natAbs ≤ L) (hc : SimpleCycle G w) :
    (cost f w).natAbs ≤ rawSize L :=
  (pairing_bound hf (hc.size hl hv)).trans (Nat.mul_le_mul_right _ hd)

theorem first_bound (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hf : ∀ j, (f j).natAbs ≤ L) (hu : SimpleCycle G u) (hv' : SimpleCycle G v)
    (l : Fin d) : (cancel f (effect u) (effect v) l).natAbs ≤ firstSize L := by
  unfold cancel
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (cost_small hd hl hv hf hu) (hv'.size hl hv _))
    (Nat.mul_le_mul (cost_small hd hl hv hf hv') (hu.size hl hv _))

theorem witness (hi : BothSigns G i) (hp : π.Proper G) (he : 0 < cost π.row u) :
    ∃ v, SimpleCycle G v ∧ cancel π.row (effect u) (effect v) i ≠ 0 := by
  rcases le_or_gt (effect u i) 0 with h|h
  · obtain ⟨v,hv,hv'⟩ := hi.1
    have := mul_pos he hv'
    have := mul_nonpos_of_nonneg_of_nonpos (hp.cycles _ hv) h
    refine ⟨v,hv,?_⟩
    change cost π.row u * effect v i - cost π.row v * effect u i ≠ 0
    omega
  · obtain ⟨v,hv,hv'⟩ := hi.2
    have := mul_neg_of_pos_of_neg he hv'
    have := mul_nonneg (hp.cycles _ hv) h.le
    refine ⟨v,hv,?_⟩
    change cost π.row u * effect v i - cost π.row v * effect u i ≠ 0
    omega

theorem choose (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hi : BothSigns G i) (hp : π.Proper G) (hf : π.Small L) :
    ∃ a b : Row d, liftRow a ∈ cycleSpace G ∧ 0 < pairing π.row a ∧
      liftRow b ∈ wall (cycleSpace G) π.row ∧ 0 < b i ∧
      (∀ j, (a j).natAbs ≤ L*L) ∧ (pairing π.row a).natAbs ≤ rawSize L ∧
      ∀ j, (b j).natAbs ≤ firstSize L := by
  obtain ⟨u,hu,he⟩ := hp.2
  obtain ⟨v,hv',hne⟩ := witness hi hp he
  have h₁ : liftRow (effect u) ∈ cycleSpace G := Submodule.subset_span ⟨u,hu,rfl⟩
  have h₂ : liftRow (effect v) ∈ cycleSpace G := Submodule.subset_span ⟨v,hv',rfl⟩
  let b := cancel π.row (effect u) (effect v)
  have h₃ := cancel_wall π.row h₁ h₂
  have hb : ∀ j, (b j).natAbs ≤ firstSize L := first_bound hd hl hv hf.1 hu hv'
  have hc := cost_small hd hl hv hf.1 hu
  rcases lt_or_gt_of_ne hne with hn|hn
  · have hm : liftRow (-b) ∈ wall (cycleSpace G) π.row := by
      rw [show liftRow (-b) = -liftRow b by ext; simp [liftRow]]
      exact Submodule.neg_mem _ h₃
    refine ⟨_,_,h₁,he,hm,neg_pos.mpr hn,hu.size hl hv,hc,fun j => ?_⟩
    rw [Pi.neg_apply,Int.natAbs_neg]
    exact hb j
  exact ⟨_,_,h₁,he,h₃,hn,hu.size hl hv,hc,hb⟩

end VASS.Ordinary.Raw.Axis
