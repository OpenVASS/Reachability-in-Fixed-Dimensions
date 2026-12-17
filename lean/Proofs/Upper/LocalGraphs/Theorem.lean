import Statements.LocalGraphs
import Proofs.Upper.StripCells.Route

/-! A return walk belongs to the component of its starting
control. Thus replacing the full graph of a position by this
component preserves the offers at the actual marking. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}


theorem CutGraphs.sub (h : CutGraphs G A L a b) (ha : a ≤ p) (hb : q ≤ b) :
    CutGraphs G A L p q :=
  fun j hj hk => h j (ha.trans hj) (hk.trans_le hb)

theorem CutGraphs.mono (h : CutGraphs G A L a b) (hl : L ≤ M) : CutGraphs G A M a b := by
  intro j hj hk x hx
  obtain ⟨Q,hQ,h₁,h₂⟩ := h j hj hk x hx
  exact ⟨Q,hQ,h₁.trans hl,h₂⟩

theorem cut_component (hj : Slot G J) (hl : J.graph.length ≤ L)
    (hu : Run G C.start u J.start) (he : C.word = (u++J.word)++v) :
    CutGraphs G C L u.length (u.length+J.word.length+1) := by
  intro t ha hb y hy
  have hp := Visit.control hj hu he ha (Nat.le_of_lt_succ hb) hy
  refine ⟨J.graph,hj.sub,hl,?_⟩
  funext z
  apply propext
  constructor
  · intro h
    apply Conic.mono h
    rintro _ ⟨w,hw,hw'⟩
    exact ⟨w,⟨Letter.inside hj hp hw.trace,hw.legal,hw.zero⟩,hw'⟩
  intro h
  apply Conic.mono h
  rintro _ ⟨w,hw,hw'⟩
  exact ⟨w,⟨hw.trace.mono hj.sub,hw.legal,hw.zero⟩,hw'⟩

theorem cut_route (hl : ∀ J ∈ js, J.graph.length ≤ L)
    (hr : Itinerary js bs x w y) (hs : ∀ J ∈ js, Slot G J) (hb : bs ⊆ G)
    (hu : Run G C.start u x) (he : C.word = u++w) :
    CutGraphs G C L u.length (C.word.length+1) := by
  induction hr generalizing u with
  | last J =>
    have hx : C.word.length = u.length+J.word.length := by rw [he,List.length_append]
    rw [hx]
    exact cut_component (v := []) (hs _ List.mem_cons_self) (hl _ List.mem_cons_self)
      hu (by simpa using he)
  | @step J js bs e x w y hf _ ih =>
    have hj := hs _ List.mem_cons_self
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hb
    have hu' := (hu.append hj.word).append (Run.single ha hf)
    have h₁ := cut_component (C := C) (v := e::w) hj (hl _ List.mem_cons_self)
      hu (by rw [he,List.append_assoc])
    have h₂ := ih (fun _ h => hl _ (List.mem_cons_of_mem _ h))
      (fun _ h => hs _ (List.mem_cons_of_mem _ h)) hb hu' (by simp [he])
    intro t ht ht'
    rcases lt_or_ge t (u.length+J.word.length+1) with h|h
    · exact h₁ t ht h
    exact h₂ t (by simpa only [List.length_append,List.length_singleton] using h) ht'

open Private

theorem local_cells : LocalCells := by
  obtain ⟨c,hc⟩ := Exchange.size
  refine ⟨c,?_⟩
  intro d a b T L G A H i hd hl hv hg hr hs hf
  obtain ⟨J,u,v,hj,hu,he,rfl,rfl⟩ := hs
  let n := u.length + J.word.length
  have hn : n ≤ A.word.length := by simp [he,n]
  have hw : A.word.take n = u ++ J.word := by
    rw [he,show n = (u ++ J.word).length by simp [n],List.take_left]
  have ht : Run G A.start (A.word.take n) J.finish := hw.symm ▸ hu.append hj.word
  let B := T + radius L*L
  have hT : T ≤ B := Nat.le_add_right ..
  have hx : A.start.stock i ≤ B := by simpa using (bounded (Q := G) hf hT).start
  obtain ⟨Q,hq,hs⟩ := covered_route ht.walk
  have hv' : BoundUpdates Q L := fun _ h => hv _ (hq.graph h)
  have hl' := hq.size.trans hl
  have hg' := (cycleSpace_mono hq.graph).trans hg
  let D := rows A H i
  let K := strip Q A.start D i B
  obtain ⟨C,hp,hstart⟩ := Private.product hq hs ht hg hr hn hf hT
  have hv'' : BoundUpdates K L := fun _ h => hv' (Travel.relabel (control B) _) (strip_map.edge _ h)
  refine ⟨B,K,C,hp,hv'',?_,?_⟩
  · apply hp.length.trans
    apply le_trans _ (Nat.mul_le_mul_left _ (hc L).2)
    unfold factor
    rw [mul_left_comm (T+1)]
    exact Nat.mul_le_mul hl (width_bound ..)
  have hmap : C.word.map (Store.project B) = u ++ J.word := hp.word.trans hw
  obtain ⟨l,w,hel,el,ew⟩ := List.map_eq_append_iff.mp hmap
  have hlen : l.length = u.length := by rw [← el,List.length_map]
  have hr' : Run K C.start (l++w) C.finish := hel ▸ hp.run
  obtain ⟨x,hlx,hwx⟩ := hr'.cut
  have hb := local_limit hp hf hel hlx
  have hlx' : Run K (up i B A.start) l x := hstart ▸ hlx
  have hy : Seen Q A.start i B x := ⟨l,hlx'.mono strip_sub⟩
  have hback := Private.back hq hx hj hu hw hlx' hwx el ew
  obtain ⟨js,bs,hroute⟩ := component_split _ _ _ _ hwx
  have hd₁ : ∀ j ∈ D, Plane.Parallel Q i j := Private.parallel hg'
  have hd₂ : ∀ j ∈ D, Plane.Parallel Q j i :=
    fun _ h => Private.reverse hr (Unraised.inside hf) hg' h
  have hc' : C.word.length = u.length+J.word.length := hp.count
  rw [← hc',← hlen]
  rcases Private.split hs hx hd₁ hd₂ hv' hd hl' (T := T) le_rfl hy hwx hb hroute hback with h|h
  · exact .inl ⟨pools hroute hlx hel hv'' h hroute.count,
      cut_route h hroute.itinerary hroute.slots hroute.bridges hlx hel⟩
  have hv₁ : BoundUpdates K (L+K.length) :=
    fun _ e j => (hv'' _ e j).trans (Nat.le_add_right ..)
  exact .inr (pools hroute hlx hel hv₁
    (fun _ e => (hroute.slots _ e).length_le.trans (Nat.le_add_left ..)) (h.trans (hc L).1))

end VASS.Ordinary.Raw.Terminal.Outer
