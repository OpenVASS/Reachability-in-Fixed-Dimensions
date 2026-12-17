import Proofs.Upper.ResidueStops.Attach

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}

variable {I : Type} {R : I → Site d} {C : CheckList d} {H N X : ℕ} {α : Stock d}
  {Z : MovementPlan d} {cs : List (Chunk d)} {m : List (MovementPlan d)}
  {l : List (Slice d)} {P : Slice d}

namespace CheckList

structure Ordered (G : List (Arc d)) (J W : Finset (Fin d)) (R : I → Site d)
    (x : Config d) (w : List (Arc d)) (y : Config d) (m : List (MovementPlan d))
    (s H S D N : ℕ) (α : Stock d) (l : List (Slice d)) : Prop where
  count : l.length = m.length
  route : ProposedRoute G J R s H S D x.pc y.pc W (marking x) l
  design : Slice.Design J N α l
  total : Slice.total l = billSum (m.flatMap MovementPlan.sites)
  ref : ∀ i, (D : ℤ) ∣ effect w i - Slice.reference l i

theorem Ordered.cons (hc : C.Released G Z.part u Z.sites D S H)
    (ha : Z.part.Good G s h U) (hp : (C.slice Z.part).Proposed G J R s H S D)
    (ht : MovementPlan.Tests J N α (Z::m))
    (hl : Ordered G J Z.part.after R Z.part.finish w y m s H S D N (Z.following α) l) :
    Ordered G J Z.part.waiting R Z.part.start (Z.part.word++w) y (Z::m)
      s H S D N α (C.slice Z.part::l) := by
  refine ⟨by simp [hl.count],hc.cons_route ha hp hl.route,hc.cons_design ht hl.design,?_,?_⟩
  · rw [List.flatMap_cons,Timed.bill_add,← hl.total]
    simp only [Slice.total,List.map_cons,List.sum_cons,hc.moves]
  · intro i
    change (D : ℤ) ∣ effect (Z.part.word ++ w) i -
      (effect (bare C.script) i + Slice.reference l i)
    rw [effect_append,add_sub_add_comm]
    exact dvd_add (by rw [← neg_sub];exact dvd_neg.mpr (hc.preserve i)) (hl.ref i)

theorem order (hs : Sweep G s h U W x w y cs) (hj : W ⊆ J) (hd : 0 < D)
    (hn : G.length * D^d ≤ s) (hv : BoundUpdates G s) (hS : s ≤ S) (hh : H ≤ h)
    (he : m.map MovementPlan.part = cs)
    (hd₀ : ∀ Z ∈ m, Licensed G Z.part L h Z.sites)
    (hl : (m.flatMap MovementPlan.sites).length ≤ s)
    (ht : MovementPlan.Tests J N α m) (hR : ContainsSites R (m.flatMap MovementPlan.sites)) :
    ∃ l, Ordered G J W R x w y m s H S D N α l := by
  induction hs generalizing m α with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp he
    exact ⟨[],rfl,.nil,trivial,rfl,fun i => by simp [Slice.reference]⟩
  | cons ha _ ih =>
    cases m with
    | nil => contradiction
    | cons Z m =>
      obtain ⟨rfl,he'⟩ := List.cons.inj he
      have hZ := hd₀ _ List.mem_cons_self
      obtain ⟨C,_,hc⟩ := hZ.stops D S H hd hh
      rw [List.flatMap_cons,List.length_append] at hl
      rw [List.flatMap_cons] at hR
      have hp := hc.proposed hZ ha hn hv (by omega) hS
        (fun Y hy => hR _ (List.mem_append_left _ hy)) hj
      obtain ⟨l,hl⟩ := ih (ha.progress.1.trans hj) he'
        (fun _ hm => hd₀ _ (List.mem_cons_of_mem _ hm)) (by omega) ht.2
        (fun Y hy => hR _ (List.mem_append_right _ hy))
      exact ⟨_,hl.cons hc ha hp ht⟩

end CheckList
end VASS.Ordinary.Raw.Terminal
