import Proofs.Upper.PortLength.Inequalities
import Proofs.Upper.Single.Cost

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


variable {P R Q : ℕ} {A F : Model d} {H : Type} [Fintype H]

open Journey

namespace Model

def lowerRows (A : Model d) [DecidableEq A.X] :
    Fin d ⊕ Fin d → A.X → ℤ :=
  Sum.elim (fun i => one (A.left i)) (fun i => one (A.right i))

def minimum (J : Journey d) (L : ℕ) : Fin d ⊕ Fin d → ℤ :=
  Sum.elim (fun i => clip L J.start i) (fun i => clip L J.finish i)

def clipped (A : Model d) [DecidableEq A.X] (J : Journey d) (L : ℕ) : Model d :=
  A.impose A.lowerRows (minimum J L)

variable [DecidableEq A.X]

theorem Local.old_floors (h : A.Local J.start.stock J.finish.stock P R) (L : ℕ) :
    ∀ i, minimum J L i ≤ Linear.read (A.lowerRows i) A.old := by
  rintro (i|i)
  · rw [minimum,lowerRows,Sum.elim_inl,Sum.elim_inl,read_one]
    exact Int.ofNat_le.mpr ((min_le_left _ _).trans (congrFun h.start.symm i).le)
  · rw [minimum,lowerRows,Sum.elim_inr,Sum.elim_inr,read_one]
    exact Int.ofNat_le.mpr ((min_le_left _ _).trans (congrFun h.finish.symm i).le)

def surcharge (L : ℕ) := L+2*L*L

theorem Local.clip (h : A.Local J.start.stock J.finish.stock P R) (hd : d ≤ L) :
    (A.clipped J L).Local J.start.stock J.finish.stock (P+surcharge L) R := by
  apply h.impose (h.old_floors L)
  · rw [Fintype.card_sum,Fintype.card_fin]
    unfold surcharge
    omega
  · rintro (i|i) j <;> exact one_fits _ _ (Nat.pow_pos (by decide))
  · rintro (i|i)
    · rw [minimum,Sum.elim_inl,Int.natAbs_natCast]
      exact (min_le_right ..).trans ((show 2*L*L ≤ R+surcharge L by
        unfold surcharge;omega).trans (Gap.exp _))
    · rw [minimum,Sum.elim_inr,Int.natAbs_natCast]
      exact (min_le_right ..).trans ((show 2*L*L ≤ R+surcharge L by
        unfold surcharge;omega).trans (Gap.exp _))

theorem Local.new_floors (h : A.Local J.start.stock J.finish.stock P R)
    {v : (A.clipped J L).X → ℕ} (hv : (A.clipped J L).Same v) :
    A.Same (v ∘ Sum.inl) ∧
      (∀ i, Raw.clip L J.start i ≤ (A.clipped J L).input v i) ∧
      (∀ i, Raw.clip L J.finish i ≤ (A.clipped J L).output v i) := by
  obtain ⟨he,hf⟩ := impose_sound (h.old_floors L) hv
  refine ⟨he,fun i => ?_,fun i => ?_⟩
  · have e := hf (.inl i)
    rw [minimum,lowerRows,Sum.elim_inl,Sum.elim_inl,read_one] at e
    exact Int.ofNat_le.mp e
  · have e := hf (.inr i)
    rw [minimum,lowerRows,Sum.elim_inr,Sum.elim_inr,read_one] at e
    exact Int.ofNat_le.mp e

end Model
end VASS.Ordinary.Raw.Chain
