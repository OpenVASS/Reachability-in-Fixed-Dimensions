import Proofs.Upper.ExactStores.Kernel

/-! Failed cumulative tests use the original prefix and its offers.
The rank loss allows the entire failed prefix to be treated at once. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {M' L' T : ℕ} {Q : List (Arc d)} {E : Finset (Fin d)}
    {x' y' x'' y'' : Config d} {g : ℕ → ℕ} {i : Fin d}

theorem kernel_failure (h : ¬RaisedOnKernel K H D A B n) :
    ∃ i ∈ Unraised K A.waiting A.start.pc (marking A.start) B (A.word.take n),
      ∃ v ∈ silentSpace H D, v i ≠ 0 := by
  unfold RaisedOnKernel at h
  push Not at h
  obtain ⟨i,hi,ha,hf⟩ := h
  exact ⟨i,Unraised.mem.mpr ⟨hi,hf⟩,ha⟩

theorem ExactMap.next_run (h : ExactMap G K f D) (hg : cycleSpace G ≤ H)
    (hd : D ⊆ A.waiting) (hl : K.length ≤ L) (hv : BoundUpdates K M)
    (hw : Run K A.start A.word A.finish) (hf : ¬RaisedOnKernel K H D A B n) :
    let E := Unraised K A.waiting A.start.pc (marking A.start) B (A.word.take n)
    ∃ (Q : List (Arc d)) (g : ℕ → ℕ) (y x' y' : Config d) (u : List (Arc d)),
      Q.length ≤ storedSize d L B ∧ BoundUpdates Q M ∧
      Run K A.start (A.word.take n) y ∧
      ExactRun K Q g E A.start y (A.word.take n) x' y' u ∧ ExactMap G Q (f ∘ g) (D ∪ E) ∧
      rankOn (cycleSpace Q) A.waiting + rankOn H D + 1 ≤ rankOn H A.waiting := by
  intro E
  obtain ⟨i,hi,ha⟩ := kernel_failure hf
  obtain ⟨y,hy⟩ := CutStock.state hw n
  have hb : Travel.Below E (marking A.start) (A.word.take n) B :=
    fun u v he i hi => Unraised.bounded u v he i hi
  obtain ⟨Q,g,x',y',u,hl',hv',hh⟩ := exact_run hl hv hy hb
  exact ⟨Q,g,y,x',y',u,hl',hv',hy,hh,h.comp hh.toExactMap,
    h.two_losses hh.toExactMap hg hd Unraised.inside hi ha⟩

theorem kernel_selection : KernelSelection := by
  obtain ⟨c,hc⟩ := local_failed
  refine ⟨c,?_⟩
  intro d G K f H D A L s B r n hd hl hv hg hm hw hs hD hr hp hn hf M a b T ha hb m ho
  obtain ⟨i,hi,he⟩ := kernel_failure hf
  obtain ⟨_,hy⟩ := CutStock.state hw n
  have h' := hm.next hg hD Unraised.inside hi he hp
  exact hc K A L s B r T n hd hl hv hw hs hr hn ⟨K,RouteSupport.all hy.subset,h'⟩ a b ha hb m ho

end VASS.Ordinary.Raw.Terminal
