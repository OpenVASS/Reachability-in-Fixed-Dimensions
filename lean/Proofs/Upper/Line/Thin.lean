import Proofs.Upper.Line.Walk
import Proofs.Upper.Visits.Values

namespace VASS.Ordinary.Raw.Line

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c a h : List (Arc d)} {cs : List (List (Arc d))}

open Linear Linear.Ordered Linear.Grouping

def Thin (G : List (Arc d)) :=
  ∀ i, ¬Silent G i → ∀ p u v, Walk G p u p → Walk G p v p →
    effect u i = effect v i → effect u = effect v

theorem thin (h : cycleRank G ≤ 1) : Thin G := by
  intro i hi p u v hu hv he
  have ha : Active (cycleSpace G) (Visits.unitRow i) := by
    unfold Silent at hi
    push Not at hi
    obtain ⟨c,hc,hne⟩ := hi
    refine ⟨liftRow (effect c),Submodule.subset_span ⟨c,hc,rfl⟩,?_⟩
    rw [Visits.eval_unit,liftRow]
    exact_mod_cast hne
  have hm : liftRow (effect u) - liftRow (effect v) ∈
      wall (cycleSpace G) (Visits.unitRow i) := by
    refine mem_wall.mpr ⟨(cycleSpace G).sub_mem (closed_space hu) (closed_space hv),?_⟩
    rw [Visits.eval_unit,Pi.sub_apply,liftRow,liftRow,he,sub_self]
  have hz : ⊥ = wall (cycleSpace G) (Visits.unitRow i) := by
    apply equal_space bot_le
    have := dim_lt ha.wall_lt
    unfold cycleRank at h
    omega
  rw [← hz,Submodule.mem_bot,sub_eq_zero] at hm
  funext j
  have he' := congrFun hm j
  unfold liftRow at he'
  exact_mod_cast he'

theorem Thin.reverse (h : Thin G) : Thin (back G) := by
  intro i hi p u v hu hv he
  have hu' := hu.reverse
  have hv' := hv.reverse
  rw [back_back] at hu' hv'
  have ht := h i (fun e => hi e.reverse) p _ _ hu' hv' (by rw [effect_back,effect_back,he])
  funext j
  have := congrFun ht j
  rwa [effect_back,effect_back,neg_inj] at this

theorem Thin.same (h : Thin G) (hi : ¬Silent G i) (hr : ReachControl G q p)
    (hu : Walk G p u q) (hv : Walk G p v q) (he : effect u i = effect v i) :
    effect u = effect v := by
  obtain ⟨w,hw⟩ := hr
  have ht := h i hi p _ _ (hu.append hw) (hv.append hw)
    (by rw [effect_append,effect_append,he])
  funext j
  have := congrFun ht j
  rwa [effect_append,effect_append,add_left_inj] at this

theorem Thin.config (h : Thin G) (hi : ¬Silent G i) (hr : ReachControl G y.pc x.pc)
    (hu : Run G x u y) (hv : Run G x v z) (hp : y.pc = z.pc)
    (he : y.stock i = z.stock i) : y = z := by
  have hz : Walk G x.pc v y.pc := hp.symm ▸ hv.walk
  have ht := h.same hi hr hu.walk hz (by have := hu.effect_eq i;have := hv.effect_eq i;omega)
  apply Config.eq hp
  intro j
  have := hu.effect_eq j
  have := hv.effect_eq j
  have := congrFun ht j
  omega

end VASS.Ordinary.Raw.Line
