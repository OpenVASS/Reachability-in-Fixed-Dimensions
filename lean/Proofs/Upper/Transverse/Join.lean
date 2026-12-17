import Proofs.Upper.Room.Split
import Proofs.Upper.LineBound.Local
import Statements.IntervalCut

namespace VASS.Ordinary.Raw.Reward

open Chain

variable {d D E K B R r M : ℕ} {J : Journey d} {P : ℕ → ℕ → ℕ → ℕ → Prop}
    {G u v : List (Arc d)} {x y z : Config d}

theorem AtFactor.join (h : AtFactor P ⟨G,u,x,y⟩ r M D)
    (g : AtFactor P ⟨G,v,y,z⟩ r M E) : AtFactor P ⟨G,u++v,x,z⟩ r M (D+E+1) := by
  classical
  obtain ⟨s,hs,hs'⟩ := h
  obtain ⟨t,ht,ht'⟩ := g
  refine ⟨s ∪ t,(Finset.card_union_le ..).trans (by omega),?_⟩
  intro B R hb hd hr ha hc hp
  have hh : 0 < B := by omega
  have h₁ := Nat.pow_le_pow_right hh (Nat.le_add_right D E)
  have h₂ := Nat.pow_le_pow_right hh (Nat.le_add_left E D)
  have hm : B^D+B^E ≤ B^(D+E+1) := by
    rw [pow_succ]
    exact (Nat.add_le_add h₁ h₂).trans (by rw [← mul_two];exact Nat.mul_le_mul_left _ hb)
  obtain ⟨A,hA⟩ := hs' B R hb (by omega) (by omega)
    (fun i hi => ha i (Finset.mem_union_left _ hi))
    ((Nat.mul_le_mul_right _ (by omega)).trans hc) hp
  obtain ⟨C,hC⟩ := ht' B R hb (by omega) (by omega)
    (fun i hi => ha i (Finset.mem_union_right _ hi))
    ((Nat.mul_le_mul_right _ (by omega)).trans hc) hp
  exact ⟨_,(hA.join hC).enlarge hm⟩

theorem cut_space (hD : 6 ≤ D) (hk : K ≤ D) (hb : D ≤ B) (hr : B^D ≤ R)
    (hw : WideRange r M B R) : K*(1+r) ≤ M := by
  have h₁ : K ≤ 2^B := (hk.trans hb).trans (Gap.exp _)
  have h₂ : 1+r ≤ 2^(B+1) := by obtain ⟨h,_⟩ := hw;omega
  have h₃ : B+(B+1) ≤ B^D := by
    have hm := Nat.mul_le_mul_left B (show 3 ≤ B by omega)
    rw [← sq] at hm
    exact (show _ ≤ B^2 by omega).trans (Nat.pow_le_pow_right (by omega) (by omega))
  apply (Nat.mul_le_mul h₁ h₂).trans
  rw [← pow_add]
  exact (Gap.exp_mono (h₃.trans hr)).trans hw.2

theorem no_space (hD : 6 ≤ D) (hk : K ≤ D) (h : ¬K*(1+r) ≤ M) :
    AtFactor WideRange J r M D := by
  refine ⟨∅,by simp,?_⟩
  intro B R _ hb hr _ _ hw
  exact False.elim (h (cut_space hD hk hb hr hw))

end VASS.Ordinary.Raw.Reward
