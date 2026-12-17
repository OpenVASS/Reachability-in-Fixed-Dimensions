import Proofs.Upper.PreparedStage.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

variable {G T V : ℕ → ℕ}
    {U : ℕ}

theorem exponent_formula (n : ℕ) : 32 * Loss.exponent n = 128^(2^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ (2:ℕ),pow_mul,← ih,Loss.exponent]
    ring

def totalCalls (i : ℕ) := 2*(calls i * Common.rounds (i+1)+1)+1

def jointCost (i m : ℕ) := m^(Joint.growth (i+1)^Joint.steps (i+1))

def observationCost (i m : ℕ) := jointCost i m^(11*(i+1+1))

theorem cast_joint (i m : ℕ) : (jointCost i m : ℝ) = Joint.bound m (i+1) := by
  simp only [jointCost,Nat.cast_pow,Joint.bound,Joint.coeff]

theorem cast_observation (i m : ℕ) : (observationCost i m : ℝ) = Common.bound m (i+1) := by
  rw [observationCost,Nat.cast_pow,cast_joint]
  rfl

theorem common_bound {α : Type} {P : Family α} {I M : α → ℕ}
    (hi : Within P I) (hm : Within P M) :
    Within P (fun x => totalCalls (I x)) ∧
    Within P (fun x => jointCost (I x) (M x)) ∧
    Within P (fun x => observationCost (I x) (M x)) := by
  have ht := (hi.add (.const 1)).add (.const 1)
  have hr := ((Within.const 3).mul ((ht.pow ht).add (.const 1))).add (.const 3)
  have hs := ht.pow (.const 3)
  have he : Within P (fun x => Loss.exponent (Loss.steps (I x+1))) :=
    ((Within.const 128).pow ((Within.const 2).pow hs)).lower fun x => by
      rw [← exponent_formula]
      exact Nat.le_mul_of_pos_left _ (by decide)
  have hg := ((Within.const 100).add ((Within.const 128).mul he)).mul (.const 200)
  have hj := (ht.mul ((ht.pow (.const 2)).add (.const 1))).add (.const 1)
  have hc := hm.pow (hg.pow hj)
  have h := ((hs.add hj).add (.const 1)).add ht
  exact ⟨((Within.const 2).mul ((hr.mul h).add (.const 1))).add (.const 1),hc,
    hc.pow ((Within.const 11).mul ht)⟩

end CI

end VASS.Ordinary.Travel.Pricing
