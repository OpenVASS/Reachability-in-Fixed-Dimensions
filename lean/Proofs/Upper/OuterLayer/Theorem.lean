import Statements.OuterExit
import Proofs.Upper.OuterLayer.Restore
import Proofs.Upper.OuterMiddle.Theorem

/-! Each last-rank exit supplies an ordinary part. The common product
allowance may depend on the reported prices. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Mixed

variable {d L K P M r n h : ℕ} {H : Space d} {F Z : Journey d}
  {s t : Chain d} {u v : Mixed.Tree d (Last d)}
  {G : List (Arc d)} {x y : Config d} {A : Middle d} {C : Finset (Stock d)}

theorem OrdinaryPart.enlarge {j : ℕ} (hs : OrdinaryPart G x y r K n)
    (hk : K ≤ M) (hn : n ≤ j) : OrdinaryPart G x y r M j := by
  obtain ⟨s,hv,hp,he,hm⟩ := hs
  exact ⟨s,hv.mono hk,hp,he,hm.trans (Nat.mul_le_mul hn (by omega))⟩

theorem exit_layer : ExitLayer := by
  obtain ⟨a,ha⟩ := outer_middle
  refine ⟨a,?_⟩
  intro d r P K n h q U B G x y u hd hu hex
  refine restore_layer hu (by omega) ?_
  intro z hz
  obtain ⟨J,hj,hg⟩ := hex z hz
  have hv := hu.valid z hz
  have hr : dimension (cycleSpace z.visit.graph) = r := hv.2.1
  rw [← hr]
  obtain ⟨h₁,h₂⟩ := ha (U := U) z.visit _ J hd hv.1 le_rfl hj
  rcases hg with h | ⟨A,W,V,X,Y,hw,he,hc,h⟩
  · exact (h₁ h).enlarge (Nat.le_add_right ..) (by omega)
  obtain ⟨hp,hm⟩ := h₂ A W V X Y hw he hc
  rcases h with h | ⟨l,p,R,E,M,S,T,I,m,g,hv,hI,hl,ht,hrep,hb⟩
  · exact (hp h).enlarge (Nat.le_add_right ..) (by omega)
  exact (hm T I m g hv hI ht hrep).enlarge (Nat.add_le_add_left hb _) (by omega)

end VASS.Ordinary.Raw.Terminal.Outer
