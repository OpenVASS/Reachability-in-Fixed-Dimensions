import Proofs.Upper.GroupedPorts.Rows

namespace VASS.Ordinary.Raw.Grouping

open Chain Linear
variable {d p q r k b L M N B R P Q D : ℕ}
    {x y z X Y Z : Config d} {i j l : Fin d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d} {A : Model d}

open Journey

theorem first_old (hx : f.Ties s J.start K.start) (hh : A.input A.old = K.start.stock)
    (i : Fin d) :
    Linear.read (row A f (.inr (.inl i))) (wrap A J f s).old = f.offset J.start.pc i := by
  rw [first]
  change (f.weight i : ℤ)*J.start.stock i - A.input A.old (f.index i) - s i = _
  rw [hh,hx.row]
  omega

theorem last_old (hy : f.Ties s J.finish K.finish) (hh : A.output A.old = K.finish.stock)
    (i : Fin d) :
    Linear.read (row A f (.inr (.inr i))) (wrap A J f s).old = f.offset J.finish.pc i := by
  rw [last]
  change (f.weight i : ℤ)*J.finish.stock i - A.output A.old (f.index i) - s i = _
  rw [hh,hy.row]
  omega

variable {v : Vars A → ℕ}

theorem extract (hx : f.Ties s J.start K.start) (hy : f.Ties s J.finish K.finish)
    (h : A.Local K.start.stock K.finish.stock P R)
    (hv : (wrap A J f s).Same v) :
    A.Same (v ∘ Sum.inl) ∧
    f.Ties (slack v) (atStock J.start (left v)) (atStock K.start (A.input (v ∘ Sum.inl))) ∧
    f.Ties (slack v) (atStock J.finish (right v)) (atStock K.finish (A.output (v ∘ Sum.inl))) := by
  have hh (j) : Linear.read (row A f j) v =
      Linear.read (row A f j) (wrap A J f s).old := hv j
  refine ⟨fun j => ?_,⟨hx.1,fun i => ?_⟩,hy.1,fun i => ?_⟩
  · rw [← usual (f := f),hh,usual]
    rfl
  · have e := hh (.inr (.inl i))
    rw [first,first_old hx h.start] at e
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul,Int.natCast_add,Int.natCast_add]
    change (f.weight i : ℤ)*left v i =
      A.input (v ∘ Sum.inl) (f.index i) + (f.offset J.start.pc i : ℤ) + slack v i
    omega
  · have e := hh (.inr (.inr i))
    rw [last,last_old hy h.finish] at e
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul,Int.natCast_add,Int.natCast_add]
    change (f.weight i : ℤ)*right v i =
      A.output (v ∘ Sum.inl) (f.index i) + (f.offset J.finish.pc i : ℤ) + slack v i
    omega

theorem restore (hf : f.Sound J.graph) (hg : K.graph = J.graph.map f.edge)
    (hx : f.Ties s J.start K.start) (hy : f.Ties s J.finish K.finish)
    (h : A.Realizes K P R) (hv : (wrap A J f s).Same v) (hb : Bounded (portLimit R) v) :
    ∃ w, Run J.graph (atStock J.start (left v)) w (atStock J.finish (right v)) := by
  obtain ⟨hh,h₁,h₂⟩ := extract hx hy h.1 hv
  obtain ⟨u,hu⟩ := h.2 _ hh (fun i => hb (.inl i))
  rw [hg] at hu
  obtain ⟨w,hw,_⟩ := GuardMap.backward hf h₁ h₂ hu
  exact ⟨w,hw⟩

end VASS.Ordinary.Raw.Grouping
