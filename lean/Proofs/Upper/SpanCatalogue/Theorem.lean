import Proofs.Upper.SpanCatalogue.Support
import Proofs.Upper.SpanCatalogue.Menu
import Proofs.Upper.Potential.Theorem
import Proofs.Upper.Box.Capacity
import Proofs.Upper.VisitRule.Rank

/-! An exact support has a bounded vector offset at each control.
Apply the selected normal to obtain a single integer potential that
works for every walk in the support, including new executions. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Journey

variable {d L : ℕ} {H : Space d} {G : List (Arc d)} {f : Row d}

theorem WallLabel.transport (h : WallLabel H (cycleSpace G) f L)
    {x y : Config d} {w : List (Arc d)} (hr : Run G x w y) (hs : G ⊆ w)
    {F : Journey d} (hf : LocalBound F L) (hg : G ⊆ F.graph) :
    ∃ P, WallTransport G x.pc f L P := by
  have hb : BoundUpdates G L := fun _ ha => hf.1 _ (hg ha)
  obtain ⟨c,hc,_,_⟩ := control_offsets G x y w L hr hs hb
  let P := fun p => pairing f (c p)
  have edge : ∀ a ∈ G, P a.src + pairing f a.change = P a.dst := by
    intro a ha
    have hm := hc.edges a ha
    unfold Transmit at hm
    rw [← h.space] at hm
    have he := (mem_wall.mp hm).2
    rw [evaluate_sub,sub_eq_zero,evaluate_add,evaluate_lift,evaluate_lift,evaluate_lift] at he
    change Linear.Ordered.charge f (c a.src) + Linear.Ordered.charge f a.change =
      Linear.Ordered.charge f (c a.dst)
    exact_mod_cast he
  have walk : ∀ i u j, Walk G i u j → cost f u = P j - P i := by
    intro i u j hu
    induction hu with
    | nil => simp
    | cons ha _ ih =>
      rw [cost_cons,ih]
      have := edge _ ha
      omega
  refine ⟨P,?_,fun q => pairing_bound h.bound (hc.norm q),walk,?_,?_⟩
  · simp [P,hc.zero,pairing]
  · intro i j hij
    obtain ⟨u,hu⟩ := hij.1
    let z : Config d := ⟨i,fun _ => 0⟩
    have hv : Walk (Slot.atPoint G z).graph i u j := Slot.inside_walk hu (.self G i) hij
    have ht := Slot.atPoint_slot G z
    obtain ⟨v,_,hv,hn,_,_⟩ := cycle_erasure _ _ _ _ hv
    rw [← walk _ _ _ (hv.mono ht.sub)]
    exact (cost_bound (hv.subset.trans ht.sub) (fun _ ha => pairing_bound h.bound (hb _ ha))).trans
      (Nat.mul_le_mul_right _ ((hv.length_le hn.of_append_left).trans (hf.2 _ hg _ ht)))
  · intro z u t hu
    rw [hu.cost_eq f,walk _ _ _ hu.walk]
    omega

theorem middle_catalogue : MiddleCatalogue := by
  intro d L
  obtain ⟨C,S,hc⟩ := span_catalogue d L
  refine ⟨C,S,hc,?_⟩
  intro H
  obtain ⟨N,hn⟩ := wall_menu H (S (dimension H - 1)) L
  refine ⟨N,hn,?_⟩
  intro F A M hl h
  by_cases he : dimension H ≤ cycleRank A.core.graph
  · exact .inl (equal_space h.space he)
  right
  by_cases hd : cycleRank A.core.graph + 2 ≤ dimension H
  · exact .inl fun _ hg => (Nat.add_le_add_right (cycleRank_mono hg) 2).trans hd
  have hr : cycleRank A.core.graph + 1 = dimension H := by omega
  obtain ⟨_,hs,_,hk⟩ := hc.subgraph F hl _ h.sub
  rw [show cycleRank A.core.graph = dimension H - 1 by omega] at hk
  obtain ⟨f,hf,hw⟩ := hn.covers _ hk hs h.space hr
  exact .inr ⟨hr,f,hf,hw,hw.transport h.used.run (fun _ h => List.mem_dedup.mp h) hl h.sub⟩

end VASS.Ordinary.Raw.Terminal
