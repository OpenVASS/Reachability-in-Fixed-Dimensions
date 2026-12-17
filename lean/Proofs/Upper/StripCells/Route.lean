import Proofs.Upper.StripCells.Split
import Statements.StripCells
import Proofs.Upper.VisitSlices.Word

/-! Locate the interval in the exact store. A return at the
first original control closes the old projection inside the
support, even when none of its edges occurred on the run. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

namespace Private

theorem local_limit (hp : PrivateStore G A H i n B K C)
    (hf : i ∈ Unraised G A.waiting A.start.pc (marking A.start) T (A.word.take n))
    (he : C.word = u ++ w) (hu : Run K C.start u x) :
    Limited K x w i T := by
  rintro a b y rfl hy
  have h : A.word.take n = ((u++a).map (Travel.relabel (control B))) ++
      (b.map (Travel.relabel (control B))) := by
    rw [← hp.word,he,← List.append_assoc,List.map_append]
  have ht := Unraised.bounded _ _ h i hf
  unfold marking at ht
  rw [effect_relabel,← hp.start,← (hu.append hy).effect_eq] at ht
  exact Int.ofNat_le.mp ht

theorem back (hq : RouteSupport G A.start.pc (A.word.take n) Q)
    (hx : A.start.stock i ≤ B)
    (hj : Slot G J) (hu : Run G A.start u J.start) (hw : A.word.take n = u ++ J.word)
    (hv : Run (strip Q A.start D i B) (up i B A.start) v x)
    (hl : Run (strip Q A.start D i B) x l y)
    (ev : v.map (Store.project B) = u) (el : l.map (Store.project B) = J.word) :
    ReachControl Q (control B y.pc) (control B x.pc) := by
  have h₁ := (project_walk strip_sub hv.walk).mono hq.graph
  have h₂ := (project_walk strip_sub hl.walk).mono hq.graph
  have h : control B (up i B A.start).pc = A.start.pc := control_pack _ (by simpa using hx)
  rw [ev,h] at h₁
  have h₁' := Line.finish_unique h₁ hu.walk
  rw [el,h₁'] at h₂
  rw [h₁',Line.finish_unique h₂ hj.word.walk]
  obtain ⟨g,hg⟩ := hj.travel (.inr (.inl rfl)) (.inl rfl)
  have hs := hq.loops _ _ _ hw hu.walk _ (hj.word.walk.append hg)
  exact ⟨_,Exchange.restrict_walk hg (fun _ h => hs (List.mem_append_right _ h))⟩

theorem pools (ht : ComponentRoute K x w C.finish js bs)
    (hu : Run K C.start u x) (he : C.word = u ++ w)
    (hv : BoundUpdates K P) (hl : ∀ J ∈ js, J.graph.length ≤ P) (hn : js.length ≤ N) :
    Pooled K C u.length C.word.length P N := by
  obtain ⟨cs,hcs,hs,hp⟩ := pool_route hv hl ht.itinerary ht.slots ht.bridges hu he
  exact ⟨cs,hcs,hs.le.trans hn,hp⟩

end Private
end VASS.Ordinary.Raw.Terminal.Outer
