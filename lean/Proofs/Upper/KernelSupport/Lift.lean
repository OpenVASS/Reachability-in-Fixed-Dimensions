import Proofs.Upper.HigherRequests.Interval
import Proofs.Upper.RankDefect.Subgraph

/-! Lift any reply from a graph containing the old word. The printed
residue graph has a prescribed length, so pad it by repetitions of an
existing edge. This adds no new walks or residue classes. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {X : CheckList d} {l : List (Site d)}

namespace Reads

theorem good (hs : Reads G C K) (hc : C.Good G s h U) : C.Good K s h U :=
  ⟨hs.run hc,hc.nonempty,hc.progress,hc.entry,hc.hits,
    fun i hi u v z he hr => hc.ceiling i hi u v z he (hr.mono hs.1),
    fun i hi u v z he hr => hc.small i hi u v z he (hr.mono hs.1)⟩

theorem alphabet (hs : Reads G C K) (ha : Alphabet G P) : Alphabet K P :=
  ⟨fun _ h => ha.1 _ (hs.1 h),fun Q hQ => ha.2 Q (hQ.trans hs.1)⟩

theorem active (hs : Reads G C K) (hc : C.word ≠ []) : 0 < K.length := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hc
  exact List.length_pos_of_mem (hs.2.1 ha)

private theorem script {u : List (Event d)} (h : Script K p u q) (hk : K ⊆ G) :
    Script G p u q := by
  induction h with
  | nil => exact .nil _
  | edge he _ ih => exact .edge (hk he) ih
  | stop _ ih => exact .stop ih

theorem releases {D S : ℕ} (hs : Reads G C K) (hc : C.word ≠ []) (hd : 0 < D)
    (hx : X.Released K C w l D S T) :
    ∃ Y, CheckList.Released Y G C w l D S T := by
  have h₁ : 0 < X.graph.length := hx.size.symm ▸ Nat.mul_pos (hs.active hc) (pow_pos hd _)
  have h₂ : X.graph.length ≤ G.length * D^d := hx.size.le.trans (Nat.mul_le_mul_right _ hs.2.2)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h₁)
  let Z := X.graph ++ List.replicate (G.length * D^d - X.graph.length) a
  have ht : X.graph ⊆ Z := fun _ h => List.mem_append_left _ h
  have hu : Z ⊆ X.graph := by
    intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · exact hb
    exact (List.mem_replicate.mp hb).2 ▸ ha
  let Y := {X with graph := Z}
  have hp : Y.Printed G C.start w C.finish l D S := by
    refine ⟨hx.start,hx.finish,?_,fun b hb => hs.1 (hx.project _ (hu hb)),script hx.route ht,
      hx.word,fun v hv => hx.residue v (hv.mono hu),hx.sites,hx.distinct,hx.control,hx.checks⟩
    change Z.length = _
    simp only [Z,List.length_append,List.length_replicate]
    omega
  exact ⟨Y,hp,{hx.compare with walk := hx.compare.walk.mono ht},hx.preserve,hx.access⟩

theorem license (hs : Reads G C K) (hc : C.word ≠ []) (hl : Licensed K C M T l) :
    Licensed G C M T l := by
  refine ⟨?_,?_⟩
  · intro Y hy
    obtain ⟨hr,hg,hw⟩ := hl.sites _ hy
    exact ⟨hr,hg.trans hs.1,hw⟩
  intro D S T hd ht
  obtain ⟨Y,w,hY⟩ := hl.stops _ S _ hd ht
  obtain ⟨Z,hZ⟩ := hs.releases hc hd hY
  exact ⟨Z,w,hZ⟩

theorem priced (hs : Reads G C K) (hc : C.word ≠ []) (hp : Priced K J C n L r s h U c g) :
    Priced G J C n L r s h U c g := by
  intro R i j z hR h₁ h₂ _ h₃
  obtain ⟨x,y,hxy,t,ht,hw⟩ := hp R i j z hR h₁ h₂ h₃
  exact ⟨x,y,hxy,t,hs.license hc ht,hw⟩

end Reads
end VASS.Ordinary.Raw.Terminal.Outer
