import Proofs.Upper.FirstPanel.One
import Proofs.Upper.Return.Short

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d n b s L M B D X : ℕ} {G w u v T : List (Arc d)} {x y : Config d}
  {J U V : Finset (Fin d)} {F : Journey d} {C : Fin n → List (Arc d)}
  {A : Spine d 1 n} {c : ℕ → Row d}


namespace First

variable {g j : List (Arc d)}

theorem inputs (h : Index F J M D A) (hf : Chain.Ready L (.visit F))
    (hj : Supported J (cycleSpace F.graph)) (hl : L ≤ B) (hm : M ≤ B)
    (hb : b ≤ B) (hsq : L*L ≤ B)
    (h₁ : FixedInput F.graph J F.start.pc L b D F.start.stock ⟨u,g,U⟩)
    (h₂ : FixedInput (back F.graph) J F.finish.pc L b D F.finish.stock ⟨v,j,V⟩) :
    ∃ Z : Panel d 1 n, First F J U V B Z := by
  have hready := hf
  obtain ⟨hL,hv,_,hw,hs⟩ := hf
  obtain ⟨c,hc⟩ := Offsets.exists_offsets hw hs hv
  have he : A.space = cycleSpace F.graph := h.space.trans (space_one F)
  let Z := Panel.mk F A J c D (.fixed L b ⟨u,g,U⟩ ⟨v,j,V⟩)
  refine ⟨Z,rfl,he,rfl,rfl,rfl,?_,?_⟩
  · intro I Y s H S hB
    refine ⟨hw,h.valid.enlarge (hm.trans hB),h.basis,
      hc.potential he.symm.le,fun p i => ?_,hc.floor J hj,recorded h hw,?_⟩
    · exact (hc.norm p i).trans ((Nat.mul_le_mul_right _ hL).trans (hsq.trans hB))
    · exact ⟨by change F.start.pc = A.node 0;rw [h.node];rfl,
        by change F.finish.pc = A.node (Fin.last 1);rw [h.node];rfl,
        hl.trans hB,hb.trans hB,h₁,h₂⟩
  · exact fun _ hB => original h hready (hl.trans hB) c _ _ _ _

theorem offer (h : Index F J M D A) (hf : Chain.Ready L (.visit F))
    (hj : Supported J (cycleSpace F.graph)) (hl : L ≤ B) (hm : M ≤ B)
    (hb : b ≤ B) (hsq : L*L ≤ B) (hz : ∃ z ∈ cycleSpace F.graph, Available J z)
    (h₁ : OpenEnd F.graph J F.start F.word u b D)
    (h₂ : OpenEnd (back F.graph) J F.finish (back F.word) v b D)
    (hu : U ⊆ J) (hv : V ⊆ J)
    (hx : ∀ i ∈ U, F.start.stock i ≤ X) (hy : ∀ i ∈ V, F.finish.stock i ≤ X) :
    OnePrice F B ((X+1)*B) ∨ ∃ n, ∃ Z : Panel d 1 n, First F J U V B Z := by
  have hready := hf
  obtain ⟨_,ha,_,hw,_⟩ := hf
  obtain ⟨z,hz,he⟩ := hz
  rcases fixed_choice _ _ _ _ _ _ _ _ ha h₁ U X hu hx with ⟨f,hf⟩|⟨g,hg⟩
  · exact .inl (hf.forward hb hu hz he)
  rcases fixed_choice _ _ _ _ _ _ _ _ (Travel.reverse_update ha) h₂ V X hv hy with
    ⟨f,hf⟩|⟨j,hj'⟩
  · exact .inl (hf.backward hb hw hv hz he)
  exact .inr ⟨n,inputs h hready hj hl hm hb hsq hg hj'⟩

end First
end VASS.Ordinary.Raw.Terminal
