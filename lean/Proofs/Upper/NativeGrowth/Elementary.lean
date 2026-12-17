import Proofs.Upper.NativeGrowth.Gain
import Proofs.Upper.Axes.Budget

namespace VASS.Ordinary.Travel

variable {N h k e a b c d L V M n m X : ℕ}

open Bounds

theorem slope_formula (M n : ℕ) : 1+slope M n = (M+1)^n := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [slope,pow_succ,← ih]
    ring

namespace Growth

variable {α : Type} {F : Family α} {D L' Z : α → ℕ}

theorem gain_grade (hd : Within F D) : Within F (fun i => gainGrade (D i)) := by
  have hp : Within F (fun i => shortPower (D i)) :=
    ((hd.add (.const 3)).pow (hd.add (.const 1))).add (.const 1)
  have ha : Within F (fun i => accessGrade (D i)) :=
    (hd.add (.const 1)).mul ((hp.add hd).add (.const 20))
  exact ((hd.mul hd).add (.const 1)).mul
    (((ha.add hp).add ((Within.const 4).mul hd)).add (.const 80))

theorem gain (hd : Within F D) (hl : Within F L') (hz : Within F Z) :
    Within F (fun i => gainSize (D i) (L' i) (Z i)) :=
  (((((Within.const 2).add hd).add hl).add hz).pow
    ((Within.const 2).pow (gain_grade hd))).lower fun _ => gain_polynomial _ _ _

theorem native (hd : Within F D) (hl : Within F L') (hz : Within F Z) :
    Within F (fun i => nativeSize (D i) (L' i) (Z i)) :=
  gain (hd.add hd) hl hz

theorem budget (hd : Within F D) (hl : Within F L') (hz : Within F Z) :
    Within F (fun i => listBudget (D i) (L' i) (Z i)) :=
  (Within.const 1).add ((native hd hl hz).mul ((Within.const 1).add hz))

theorem slope_bound (hd : Within F D) (hl : Within F L') (hz : Within F Z) :
    Within F (fun i => routeSlope (D i) (L' i) (Z i)) := by
  apply (((budget hd hl hz).add (.const 1)).pow hd).lower
  intro i
  rw [← slope_formula]
  exact Nat.le_add_left ..

abbrev Params := ℕ × ℕ × ℕ

def size (p : Params) := p.1+p.2.1+p.2.2

theorem data :
    Within (elementaryFamily size) (fun p => p.1) ∧
    Within (elementaryFamily size) (fun p => p.2.1) ∧
    Within (elementaryFamily size) (fun p => p.2.2) :=
  ⟨(elementary_start size).lower (by intro p;unfold size;omega),
    (elementary_start size).lower (by intro p;unfold size;omega),
    (elementary_start size).lower (by intro p;unfold size;omega)⟩

end Growth

theorem native_growth : NativeGrowth := by
  obtain ⟨hd,hl,hz⟩ := Growth.data
  obtain ⟨c,hc⟩ := ((Growth.native hd hl hz).add (Growth.budget hd hl hz)).pair
    (Growth.slope_bound hd hl hz)
  refine ⟨c,fun d l z => ?_⟩
  obtain ⟨hu,hv⟩ := hc (d,l,z)
  exact ⟨(Nat.le_add_right ..).trans hu,(Nat.le_add_left ..).trans hu,hv⟩

end VASS.Ordinary.Travel
