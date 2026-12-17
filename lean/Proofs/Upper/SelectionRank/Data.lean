import Proofs.Upper.SelectionRank.Refine
import Proofs.Upper.Accounting.Rounds

namespace VASS.Ordinary.Raw.Terminal.Heights

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r X : ℕ} {H : ℕ → Space d} {s : ℕ → Config d}

open Function Budget

structure Parameters where
  dim : ℕ
  coefficient : ℕ
  controls : ℕ
  step : ℕ
  initial : ℕ

theorem planar_budget : ∃ b, ∀ d M m V X : ℕ, d ≤ X → M ≤ X → m ≤ X → V ≤ X →
    (1+X)*stepCost d M m V ^ m ≤ elementary b X := by
  let size (D : Parameters) :=
    max (max D.dim D.coefficient) (max D.controls (max D.step D.initial))
  have e := elementary_start size
  have hd : Bounds.Within (elementaryFamily size) Parameters.dim := e.lower
    fun _ => (le_max_left ..).trans (le_max_left ..)
  have hM : Bounds.Within (elementaryFamily size) Parameters.coefficient := e.lower
    fun _ => (le_max_right ..).trans (le_max_left ..)
  have ht : Bounds.Within (elementaryFamily size) Parameters.controls := e.lower
    fun _ => (le_max_left ..).trans (le_max_right ..)
  have hv : Bounds.Within (elementaryFamily size) Parameters.step := e.lower
    fun _ => ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hm := ((hd.add (.const 1)).mul (hM.add (.const 1))).pow hd
  have hn := hd.add ((Bounds.Within.const 2).mul hd)
  have hr := ((hd.mul hm).mul (.const 1)).mul
    (hd.mul (hn.mul (Framed.box_bound hn hd hm)))
  have hf := (hr.add (hd.mul (Framed.box_bound hd hd hm))).add (.const 1)
  have hw := hf.add ((ht.mul (hd.mul (hd.mul (.const 2)))).mul hv)
  obtain ⟨b,hb⟩ := ((Bounds.Within.const 1).add e).mul
    (((hv.add (.const 1)).mul hw).pow ht)
  refine ⟨b,fun d M m V X hd hM ht hv => ?_⟩
  have he : size ⟨d,M,m,V,X⟩ = X := by
    dsimp [size]
    omega
  have h := hb ⟨d,M,m,V,X⟩
  change (1+size ⟨d,M,m,V,X⟩)*stepCost d M m V ^ m ≤ elementary b (size ⟨d,M,m,V,X⟩) at h
  rw [he] at h
  exact h

theorem stage_data (hr : 2 ≤ r) (hd : d ≤ X) (hm : M ≤ X) (hl : m ≤ X)
    (hv : V ≤ X) (hx : 2 ≤ X) :
    generatorSize d M 1 ≤ (F r)^[5] X ∧ m*(d*(X+V+1)+1) ≤ (F r)^[5] X := by
  have h₁ := le_F 2 X
  have h₂ := h₁.trans (le_F 2 _)
  have h₃ := h₂.trans (le_F 2 _)
  have h₄ := h₃.trans (le_F 2 _)
  have h₅ := iter_index hr 5 X
  constructor
  · unfold generatorSize
    rw [one_mul]
    have h := F_two_mul (hx.trans h₂)
      (F_two_mul (F_two_mul hd hm) (hm.trans h₁))
    exact h.trans ((le_F 2 _).trans ((le_F 2 _).trans h₅))
  · have h := F_two_add (F_two_add le_rfl hv) ((by omega : 1 ≤ X).trans h₁)
    have h' := F_two_add (F_two_mul (hd.trans h₂) h) ((by omega : 1 ≤ X).trans h₃)
    exact (F_two_mul (hl.trans h₄) h').trans h₅

def PaidRank (c r : ℕ) : Prop :=
  ∀ {d M V n X : ℕ} {H : ℕ → Space d} {s : ℕ → Config d},
    (∀ p, dimension (H p) ≤ r) → (∀ p, SmallSpace (H p) M) → Stream H s V n →
    d ≤ X → M ≤ X → V ≤ X → (seen s n).card ≤ X → c+5 ≤ X →
    Linear.Bounded X (s 0).stock → ∀ a ≤ n, Linear.Bounded ((F r)^[c] X) (s a).stock

theorem planar_paid : ∃ c ≥ 2, PaidRank c 2 := by
  obtain ⟨b,hb⟩ := planar_budget
  refine ⟨b+2,by omega,?_⟩
  intro d M V n X H s hr hm hs hd hM hv hl hx hi a ha i
  exact (by_controls hr hm hi hs le_rfl le_rfl a ha i).trans
    (plain_paid (k := 2) (t := X) le_rfl (by omega : b ≤ X)
      (hb d M _ V X hd hM hl hv) le_rfl le_rfl)

end VASS.Ordinary.Raw.Terminal.Heights
