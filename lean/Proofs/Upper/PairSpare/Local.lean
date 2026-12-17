import Statements.PairSpare
import Proofs.Upper.PairReturn.Theorem
import Proofs.Upper.RankEases.Basic

/-! A charge on an omitted coordinate is bounded both by its positive
movement and by its old opening divided by the reserve parameter.
The first bounds add directly. The second use only one common upper
bound on the readings of all prefixes. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n t : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R T : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

theorem charge_nonneg (p : List (Stock d)) (i : Fin d) :
    0 ≤ expense p i + p.sum i := by
  linarith only [(abs_le.mp (abs_sum p i)).1]

theorem Exposure.empty (hα : 0 ≤ α) :
    Exposure D t 0 α x p 0 := by
  intro i
  simp [mul_nonneg hα (charge_nonneg p i)]

theorem Exposure.raise (he : Exposure D t n α x p c) (hn : n ≤ N)
    (hx : ∀ i ∈ D, 0 ≤ x i) : Exposure D t N α x p c := by
  intro i
  refine ⟨(he i).1,(he i).2.1,fun hi => ((he i).2.2 hi).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (add_nonneg (hx i hi) (expense_nonneg p i))

theorem Exposure.add (hu : Exposure D t n α x p c)
    (hv : Exposure D t N α (x+p.sum) q y) :
    Exposure D t (n+N) α x (p++q) (c+y) := by
  intro i
  obtain ⟨hc,hc',hc''⟩ := hu i
  obtain ⟨hy,hy',hy''⟩ := hv i
  simp only [Pi.add_apply,expense_append,List.sum_append,Nat.cast_add]
  refine ⟨add_nonneg hc hy,?_,?_⟩
  · linarith only [hc',hy']
  intro hi
  specialize hy'' hi
  rw [Pi.add_apply] at hy''
  rw [mul_add,add_mul]
  refine add_le_add ((hc'' hi).trans ?_) (hy''.trans ?_)
  · exact mul_le_mul_of_nonneg_left (by linarith only [show 0 ≤ expense q i from expense_nonneg q i])
      (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (abs_sum p i)).2])
    (Nat.cast_nonneg _)

theorem Exposure.none (he : Exposure D t n 0 x p c) : c = 0 := by
  funext i
  obtain ⟨h₁,h₂,_⟩ := he i
  rw [Pi.zero_apply]
  linarith only [h₁,h₂]

theorem spare_bound (hα : 0 ≤ α) (hβ : α ≤ 1) (hx : ∀ i ∈ D, 0 ≤ x i)
    (ho : ∀ i ∈ D \ R, t * travel D p ≤ x i) :
    Exposure D t 1 α x p (spareCost D R α p) := by
  intro i
  have hm := mul_nonneg hα (charge_nonneg p i)
  have hn := expense_nonneg p i
  by_cases hi : i ∈ D \ R
  · have hl := mul_le_mul_of_nonneg_right hβ (charge_nonneg p i)
    have h₀ : spareCost D R α p i ≤ expense p i := by
      rw [spareCost,if_pos hi]
      linarith only [hl,(abs_le.mp (abs_sum p i)).2]
    refine ⟨by rw [spareCost,if_pos hi]; exact div_nonneg hm (by norm_num),
      by rw [spareCost,if_pos hi]; linarith,?_⟩
    intro hd
    rw [Nat.cast_one,one_mul]
    exact (mul_le_mul_of_nonneg_left (h₀.trans (le_travel hd p)) (Nat.cast_nonneg t)).trans
      ((ho i hi).trans (le_add_of_nonneg_right hn))
  simp only [spareCost,if_neg hi,mul_zero,Nat.cast_one,one_mul]
  exact ⟨le_rfl,hm,fun hi => add_nonneg (hx i hi) hn⟩

theorem excess_iff : Excess I D R α p ↔ ¬ InsideAllowance I D R p (spareCost D R α p) := by
  constructor
  · rintro ⟨z,hz,hp,hs,i,hi,h⟩ h₀
    have he := h₀ z hz hp hs i hi
    rw [spareCost,if_pos hi] at he
    linarith only [h,he]
  intro h
  by_contra hh
  apply h
  intro z hz hp hs i hi
  rw [spareCost,if_pos hi]
  by_contra! he
  exact hh ⟨z,hz,hp,hs,i,hi,by linarith only [he]⟩

theorem no_excess : ¬ Excess I D R 1 p := by
  rw [excess_iff]
  apply not_not.mpr
  apply InsideAllowance.of_bound
  intro i hi
  rw [spareCost,if_pos hi,one_mul]
  linarith

end VASS.Ordinary.Raw.Terminal.Redemption
