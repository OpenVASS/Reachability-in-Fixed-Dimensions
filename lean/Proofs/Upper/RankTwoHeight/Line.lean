import Statements.RankTwoHeight
import Proofs.Upper.FreshSigns.Line

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}

namespace Heights

variable {f : Price d} {z : Stock d} {X Y Z : Stocking d}

theorem opposite (hr : dimension H ≤ 2) (ha : Active H f)
    (hz : z ∈ wall H f) (hi : 0 < z i) (hk : z k < 0) : Vanishes H f i := by
  let K := wall H f
  have hn : z ≠ 0 := fun he => hi.ne' (congrFun he i)
  have hd : dimension K ≠ 0 := by
    intro he
    have h₀ : K = ⊥ := Submodule.finrank_eq_zero.mp he
    exact hn (Submodule.mem_bot ℝ |>.mp (h₀ ▸ (show z ∈ K from hz)))
  have ht : dimension K < dimension H := dim_lt ha.wall_lt
  have h₁ : dimension K = 1 := by omega
  let u : K := ⟨z,hz⟩
  have hu : u ≠ 0 := fun he => hn (congrArg Subtype.val he)
  rintro y ⟨⟨hy,hp⟩,he⟩
  let v : K := ⟨y,mem_wall.mpr ⟨hy,he⟩⟩
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp h₁ v
  have h : c • z = y := congrArg Subtype.val hc
  have hc' : c ≤ 0 := by
    by_contra! hpos
    have he' : c*z k = y k := congrFun h k
    exact (mul_neg_of_pos_of_neg hpos hk).not_ge (he'.symm ▸ hp k)
  exact le_antisymm ((show c*z i = y i from congrFun h i).ge.trans
    (mul_nonpos_of_nonpos_of_nonneg hc' hi.le)) (hp i)

def factor (d M : ℕ) :=
  let R := minorSize d M
  residualSize d d R 1 + d * box d d R + 1

theorem capped (hs : SmallSpace H M) (h : Vanishes H (Visits.unitRow j) i)
    (hY : Level H B Y) (hj : Y j ≤ B) : Y i ≤ factor d M * B := by
  obtain ⟨A,ha,hd⟩ := small_equations H M hs
  obtain ⟨u,v,hu,hv,he⟩ := level_split hd (minor_pos ..) ha hY
  have hr := ha.rays
  rw [Fintype.card_fin] at hu hr
  have h₀ : Above H (Visits.unitRow j) := by
    intro x hx
    rw [Visits.eval_unit];exact hx.2 _
  have h₁ := kernel_price_bound hd hr (.inl h₀) h v hv
  have eq : read (Visits.unitRow j) v = (v j : ℤ) := by
    simp [Linear.read,Visits.unitRow,ite_mul]
  rw [eq,Int.natAbs_natCast] at h₁
  have h₂ : v j ≤ B := (Nat.le_add_left _ _).trans ((he j).le.trans hj)
  rw [← he i]
  apply (Nat.add_le_add (hu i) (h₁.trans (Nat.mul_le_mul_left _ h₂))).trans
  unfold factor residualSize
  dsimp
  rw [Nat.add_mul,Nat.add_mul]
  apply (le_of_eq _).trans (Nat.le_add_right ..)
  ring

end Heights
end VASS.Ordinary.Raw.Terminal
