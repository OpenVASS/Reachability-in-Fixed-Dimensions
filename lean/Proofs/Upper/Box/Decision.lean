import Proofs.Upper.Box.Capacity
import Proofs.Upper.Box.Shorten
import Proofs.Upper.Uniform

/-! Unconditional elementary witness and decision bounds for the class
in Statements.Bounded. The search does not query the weight vectors. -/

namespace VASS.Ordinary

open Bounds

theorem controlled_bound : ControlledBound := by
  have h := Price.basic
  have he := ((Within.const 2).pow h).mul ((Price.cap_elementary.add (.const 1)).pow h)
  obtain ⟨c,hc⟩ := he
  refine ⟨c,?_⟩
  intro d A hp ha
  obtain ⟨w,hw,hl⟩ := ha.finite_box (b := Price.cap A.size)
    (fun u v _ hu hv i => Controlled.cap (A := A) (hp i) (hu.append hv) rfl hu)
  exact ⟨w,hw,hl.le.trans ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos _) A.width_le)).trans (hc A.size))⟩

theorem elementary_search_work (c : ℕ) :
    ∃ b, ∀ s, treeBound s (elementary c s) + paddingWork c s ≤ elementary b s := by
  have hs := Price.basic
  have he : Within Price.family (elementary c) := ⟨c,fun _ => le_rfl⟩
  have h₂ := (Within.const 2).pow hs
  have h₁ := hs.add (.const 1)
  have hw : Within Price.family (fun s => nodeBound s (elementary c s)) :=
    h₁.mul ((((h₂.add h₂).add (hs.mul ((he.add (.const 1)).mul h₂))).add
      (.const 2)).pow (.const 4))
  have ht : Within Price.family (fun s => treeBound s (elementary c s)) := (h₁.pow he).mul hw
  have hp : Within Price.family (paddingWork c) :=
    (((hs.add (.const c)).add (.const 1)).add
      ((Within.const c).mul ((he.add (.const 2)).pow (.const 5)))).lower (padding_le c)
  exact ht.add hp

theorem controlled_search : ControlledSearch := by
  obtain ⟨c,hc⟩ := controlled_bound
  obtain ⟨b,hb⟩ := elementary_search_work c
  refine ⟨c,b,?_⟩
  intro d A h
  exact ⟨(A.search_yes _ _).trans ⟨Short.reachable,hc A h⟩,
    (Nat.add_le_add_right (A.search_work _) _).trans (hb _)⟩

end VASS.Ordinary
