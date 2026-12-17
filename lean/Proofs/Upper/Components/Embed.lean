import Proofs.Upper.Components.Split
import Proofs.Upper.Graph.Components

namespace VASS.Ordinary

variable {d : ℕ} {G w u : List (Arc d)} {a : Arc d} {p q r : ℕ}
    {x y z : Config d} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}
variable {f : Row d} {Q : ℕ}

theorem Slot.embed_sub {H : List (Arc d)} (h : Slot H J) (hsub : H ⊆ Store.product G f Q)
    (hf : CycleNonnegative G f) : Embedded G Q J := by
  have hs := h.sub.trans hsub
  let S : Set ℕ := {p | J.instanceOf.control p}
  have hi : Set.InjOn (Store.control Q) S := by
    intro i h₁ j h₂
    exact Store.injective_components G f hf Q J.graph hs i j
      ⟨Instance.traffic h.strong h₁ h₂,Instance.traffic h.strong h₂ h₁⟩
  have hg : J.graph.map (Store.project Q) ⊆ G := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact (Store.edge_facts (hs ha)).1
  have hn : (J.graph.map (Store.project Q)).Nodup := by
    apply h.nodup.map_on
    intro a ha b hb he
    have hs : a.src = b.src := hi (Or.inr (Or.inr ⟨_,ha,Or.inl rfl⟩))
      (Or.inr (Or.inr ⟨_,hb,Or.inl rfl⟩)) (congrArg Arc.src he)
    have ht : a.dst = b.dst := hi (Or.inr (Or.inr ⟨_,ha,Or.inr rfl⟩))
      (Or.inr (Or.inr ⟨_,hb,Or.inr rfl⟩)) (congrArg Arc.dst he)
    have hu := congrArg Arc.change he
    change a.change = b.change at hu
    cases a;cases b;simp_all only
  exact ⟨hg,hn,by simpa using clamp_length hn hg,_,hi.leftInvOn_invFunOn⟩

theorem Slot.embedded (h : Slot (Store.product G f Q) J)
    (hf : CycleNonnegative G f) : Embedded G Q J :=
  h.embed_sub (List.Subset.refl _) hf

end VASS.Ordinary
