import Proofs.Upper.PrivateStore.Construction

/-! A single failed cumulative test creates a graph with one less
projected rank. The same offer at any cut can be used in either
comparison, even after the inactive rows have been removed. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

namespace Private

theorem product (hq : RouteSupport G A.start.pc (A.word.take n) Q)
    (hc : Covered Q A.start.pc) (hr : Run G A.start (A.word.take n) y)
    (hg : cycleSpace G ≤ H) (hw : Responsive A.waiting H) (hn : n ≤ A.word.length)
    (hf : i ∈ Unraised G A.waiting A.start.pc (marking A.start) T (A.word.take n))
    (hb : T ≤ B) :
    let K := strip Q A.start (rows A H i) i B
    ∃ C, PrivateStore G A H i n B K C ∧ C.start = up i B A.start := by
  intro K
  obtain ⟨C,hr',hs,hp,ho⟩ := preserving hq hc hr hg hn hf hb
  have he : ExactMap G K (control B) {i} :=
    ⟨hp.edges,fun _ _ h => strip_map.restore _ _ h⟩
  have hi : i ∈ A.waiting := Unraised.inside hf
  have hd : ({i} : Finset (Fin d)) ⊆ A.waiting := Finset.singleton_subset_iff.mpr hi
  let V := silentSpace H {i}
  let U := working V A.waiting
  refine ⟨C.keep U,⟨ho,hr',strip_size.trans (Nat.mul_le_mul_right _ hq.size),
    hp.size,?_,hp.word,he,rfl,he.space hg,?_,?_,?_⟩,hs⟩
  · change C.start.stock = A.start.stock
    rw [hs];rfl
  · change rankOn V (working V A.waiting) + 1 ≤ _
    rw [rank_working]
    exact (Nat.add_le_add_left (hw.rank hi (Finset.mem_singleton_self i)) _).trans
      (rankOn_silent H hd).le
  · change silentSpace V (working V A.waiting) = _
    rw [silent_working]
    exact le_antisymm (fun _ h => ⟨h.1.1,h.2⟩)
      (fun _ h => ⟨⟨h.1,fun j hj => h.2 j (hd hj)⟩,h.2⟩)
  intro ha P hP
  have ha' : NoOpposite Q {i} :=
    fun p u v hu hv => ha p u v (hu.mono hq.graph) (hv.mono hq.graph)
  have hP' : Alphabet Q P := ⟨fun _ h => hP.1 _ (hq.graph h),
    fun _ h => hP.2 _ (h.trans hq.graph)⟩
  apply ha'.alphabet (B := B) _ hP'
  simp only [units,Finset.toList_singleton,List.map_singleton]
  exact strip_sub

end Private

theorem store_failure : StoreFailure := by
  intro d n T B G A H i hw hg hr hn hb hi
  obtain ⟨y,hy⟩ := CutStock.state hw n
  obtain ⟨Q,hq,hc⟩ := Private.covered_route hy.walk
  obtain ⟨C,hC,_⟩ := Private.product hq hc hy hg hr hn hi hb
  exact ⟨_,C,hC⟩

end VASS.Ordinary.Raw.Terminal.Outer
