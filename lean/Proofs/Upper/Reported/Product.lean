import Statements.Reported
import Proofs.Upper.VisitRule.Relative
import Proofs.Upper.WalkPrices.Storing

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

noncomputable section

variable {d h l r c M N P R W S Q T D E : ℕ} {I : Panel d l r}

namespace Panel

variable {H : History d l} {m : Fin l → Fin r → ℕ} {f : Fin l → Row d}

open Store Journey

variable {J : Journey d} {b : ℕ} {g : Row d} {V : Space d}

theorem drop (hs : J.Stored V g b) (G : List (Arc d)) (hg : G ⊆ product J.graph g b) :
    cycleRank G < dimension V := by
  obtain ⟨K,hk,_,h⟩ := hs.drop
  apply lt_of_le_of_lt _ (dim_lt hk)
  apply dim_le
  apply Submodule.span_le.mpr
  rintro _ ⟨u,⟨⟨p,hp⟩,_⟩,rfl⟩
  exact h G hg p u hp

theorem restore (hr : Run J.graph J.start J.word J.finish) (hl : J.graph.length ≤ N)
    (hu : BoundUpdates J.graph N) (hs : J.Stored V g b) :
    ∃ K, Product J K g b N V := by
  have hx : (read g J.start.stock).natAbs ≤ b :=
    hs.box [] J.word _ rfl (.nil _)
  have hy : (read g J.finish.stock).natAbs ≤ b :=
    hs.box J.word [] _ (List.append_nil _).symm hr
  obtain ⟨v,hv,he⟩ := hs.lift
  let K : Journey d := ⟨product J.graph g b,v,liftConfig g b J.start,liftConfig g b J.finish⟩
  refine ⟨K,rfl,rfl,rfl,he,hv,(length_bound ..).trans (Nat.mul_le_mul_right _ hl),?_,drop hs,?_⟩
  · intro a ha i
    exact hu _ (edge_facts ha).1 i
  · rintro x y n ⟨u,hw,hn⟩
    have ht : Run J.graph (forget b (atStock (packAt b J.start (read g J.start.stock)) x))
        (u.map (project b)) (forget b (atStock (packAt b J.finish (read g J.finish.stock)) y)) :=
      MultiStore.down_run (G := J.graph) (fs := [g]) (B := b) (List.Subset.refl _) hw
    rw [forget_at hx,forget_at hy] at ht
    exact ⟨_,ht,by rw [List.length_map];exact hn⟩

end Panel
end
end VASS.Ordinary.Raw.Terminal
