import Statements.Narrow
import Proofs.Upper.Variation.Fence

namespace VASS.Ordinary.Raw.Reward.Narrow

open Chain Travel Journey
variable {d L M N B D E F K T X R H p q r b : ℕ} {J : Journey d}
    {G H' W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

def width (L M : ℕ) := L*M+L*M+L*(L+L)+Chart.bound L

theorem identity {A C : ℕ} {t : ℤ}
    (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hp : π.Proper G) (hs : π.Small L)
    (hA : A ≤ L) (hC : C ≤ L) (ht : t.natAbs ≤ L)
    (he : ∀ c, SimpleCycle G c →
      (A : ℤ)*effect c i+(C : ℤ)*effect c j = t*cost π.row c)
    (hw : Run G x w y) :
    let a := fun z : Config d => (A : ℤ)*z.stock i+(C : ℤ)*z.stock j
    (a y - a x - t*(π.total x y : ℤ)).natAbs ≤ L*(L+L)+Chart.bound L := by
  have hh := Chart.estimate hd hl hv hs.1 (a := (A : ℤ)) (by simpa using hA)
    (b := -(C : ℤ)) (by simpa using hC) (s := 0) (by simp) ht
    (i := j) (j := j) (l := i) (fun c hc => by
      have := he c hc
      rw [neg_mul,zero_mul,add_zero]
      omega) hw.walk
  have hc : (cost π.row w - (π.total x y : ℤ)).natAbs ≤ L+L := by
    rw [hp.total_eq hw,Price.level,Price.level,hw.cost_eq]
    have := hs.2 x.pc
    have := hs.2 y.pc
    omega
  have ht' : (t*(cost π.row w - (π.total x y : ℤ))).natAbs ≤ L*(L+L) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ht hc
  intro a
  have eq : a y - a x - t*(π.total x y : ℤ) =
      t*(cost π.row w - (π.total x y : ℤ)) +
        Chart.error π.row j j i A (-(C : ℤ)) 0 t w := by
    dsimp only [a,Chart.error]
    rw [hw.effect_eq,hw.effect_eq]
    ring
  rw [eq]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add ht' hh)

theorem stock (hd : d ≤ L) (h : Served L J) (hs : Sector J π i j k σ F L)
    (hm : room J i j ≤ M) : Limited J.graph J.start J.word i (width L M) := by
  obtain ⟨A,C,t,ha,_,hA,hC,ht,he⟩ := hs.opposite
  let a := fun z : Config d => (A : ℤ)*z.stock i+(C : ℤ)*z.stock j
  have h₀ (z : Config d) (hi : z.stock i ≤ M) (hj : z.stock j ≤ M) :
      a z ≤ ((L*M+L*M : ℕ) : ℤ) := by
    dsimp only [a]
    exact_mod_cast Nat.add_le_add (Nat.mul_le_mul hA hi) (Nat.mul_le_mul hC hj)
  intro u v z h' hu
  have hv := (h' ▸ h.run : Run J.graph J.start (u++v) J.finish).cut_unique hu
  have hl : (z.stock i : ℤ) ≤ a z := by
    dsimp only [a]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (by omega) (by omega)) (by positivity)
  have hh {x y : Config d} {w} (hw : Run J.graph x w y) := identity hd h.length h.updates hs.proper hs.small hA hC ht he hw
  unfold room at hm
  unfold width
  rcases le_total t 0 with hneg|hpos
  · have h₁ := hh hu
    have h₂ := mul_nonpos_of_nonpos_of_nonneg hneg (Int.natCast_nonneg (π.total J.start z))
    have h₃ := h₀ J.start (by omega) (by omega)
    dsimp only [a] at hl h₃
    dsimp only at h₁
    omega
  · have h₁ := hh hv
    have h₂ := mul_nonneg hpos (Int.natCast_nonneg (π.total z J.finish))
    have h₃ := h₀ J.finish (by omega) (by omega)
    dsimp only [a] at hl h₃
    dsimp only at h₁
    omega

end VASS.Ordinary.Raw.Reward.Narrow
