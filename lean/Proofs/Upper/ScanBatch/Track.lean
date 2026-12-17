import Proofs.Upper.ScanBatch.Relax
import Proofs.Upper.ThinStore.Middle

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel Linear Linear.Ordered Linear.Grouping

variable {d l r X Y P D U L M B E K h s N a b : ℕ} {F : Journey d} {G w : List (Arc d)}
    {H : Space d} {J W V : Finset (Fin d)} {R : ℕ → ℕ}
    {T : Track d l} {C : Spine d l r} {A : Middle d} {c : ℕ → Row d} {t : List (Site d)}

namespace ScanTask

variable {Z : ScanTask d} {p q x y : ℕ}

theorem Full.relax (h₀ : Z.Full L X Y U M E) (hx : X ≤ x) (hy : y ≤ Y)
    (hm : M ≤ B) (he : E ≤ N) : Z.Full L x y U B N := by
  obtain ⟨A,hc,hs,l,T,hl,hk,hn,ht,ho⟩ := h₀
  exact ⟨A,hc.relax hx hy le_rfl,hs,l,T,hl,hk,hn,ht,ho.relax hm hy he⟩

theorem Valid.track (hv : Z.Valid L B) (hc : A.Cut Z.interval Z.left Z.right X Y U)
    (he : cycleSpace A.core.graph = Z.space) :
    ∃ l, ∃ T : Track d l, l ≤ Z.interval.graph.length+1 ∧ l ≤ L+1 ∧
      (Z.component = L → Z.interval.instanceOf.stronglyConnected → l = 1) ∧
      T.Realizes Z.interval.graph A.first A.middle A.last Z.space Z.component := by
  have h := hc.core_data hv.used hv.space
  by_cases hs : Z.component = L ∧ Z.interval.instanceOf.stronglyConnected
  · obtain ⟨T,ht⟩ := (middle_list _ _ _ _ hv.used h hv.space he hc.nonempty).2 hs.2
    exact ⟨1,T,by omega,by omega,fun _ _ => rfl,by rw [hs.1];exact ht⟩
  obtain ⟨l,T,hl,ht⟩ := h.track he hv.bound
  exact ⟨_,T,hl,hl.trans (Nat.succ_le_succ hv.used.length),
    fun he hs' => (hs ⟨he,hs'⟩).elim,ht⟩

theorem Valid.spans (hv : Z.Valid L B) (hn : ¬Z.Drop U)
    (hc : A.Cut Z.interval Z.left Z.right X Y U) (hx : X ≤ U) :
    cycleSpace A.core.graph = Z.space := by
  by_contra h
  exact hn (.inr ⟨A,hc.relax hx (Nat.zero_le _) le_rfl,
    lt_of_le_of_ne (hc.core_data hv.used hv.space).space h⟩)

end ScanTask
end VASS.Ordinary.Raw.Terminal
