import Proofs.Upper.PrivateStore.Return
import Statements.PrivateStore

/-! Construct the product using the chosen route support. Restriction
to the active rows is delayed until after the private returns lift. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

namespace Private

noncomputable abbrev rows (A : Chunk d) (H : Space d) (i : Fin d) :=
  A.waiting \ working (silentSpace H {i}) A.waiting

theorem parallel (hc : cycleSpace Q ≤ H) :
    ∀ j ∈ rows A H i, Plane.Parallel Q i j := by
  intro j hj v hv he
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
  by_contra hn
  exact h₂ (mem_working.mpr ⟨h₁,v,⟨hc hv,fun k hk => (Finset.mem_singleton.mp hk).symm ▸ he⟩,hn⟩)

theorem bounded (hf : i ∈ Unraised G W x.pc (marking x) T w)
    (hb : T ≤ B) : InBox Q (Eliminate.unit i) B x w := by
  intro a b y he hy
  have e := Unraised.bounded _ _ he i hf
  unfold marking at e
  rw [← hy.effect_eq] at e
  simpa using (Int.ofNat_le.mp e).trans hb

theorem preserving (hq : RouteSupport G A.start.pc (A.word.take n) Q)
    (hc : Covered Q A.start.pc) (hr : Run G A.start (A.word.take n) y)
    (hg : cycleSpace G ≤ H) (hn : n ≤ A.word.length)
    (hf : i ∈ Unraised G A.waiting A.start.pc (marking A.start) T (A.word.take n))
    (hb : T ≤ B) :
    let D := rows A H i
    let K := strip Q A.start D i B
    ∃ C, Run K C.start C.word C.finish ∧ C.start = up i B A.start ∧
      Prefix G A K C (control B) n ∧
      OfferStore G A K (C.keep (working (silentSpace H {i}) A.waiting)) := by
  intro D K
  have hi := bounded (Q := Q) hf hb
  have hx : A.start.stock i ≤ B := by simpa using hi.start
  have hj : ∀ j ∈ D, Plane.Parallel Q i j :=
    parallel ((cycleSpace_mono hq.graph).trans hg)
  obtain ⟨u,hu,he⟩ := Store.forward (hr.restrict hq.word) hi
  have hw : Run K (up i B A.start) u (up i B y) := hc.run hx hj hu
  let C : Chunk d := ⟨up i B A.start,up i B y,u,A.waiting,A.after⟩
  have hm : Prefix G A K C (control B) n := by
    refine ⟨fun _ h => hq.graph (strip_map.edge _ h),?_,he,?_,?_⟩
    · exact Store.forget_lift hi.start
    · change u.length = n
      rw [← List.length_map (f := Store.project B),he,List.length_take,min_eq_left hn]
    · rfl
  have hd : D ⊆ A.waiting := Finset.sdiff_subset
  exact ⟨C,hw,rfl,hm,hm.agree (working_sub ..) (strip_inactive hj)
    (hc.offers hx hj hd hq hf hb hm rfl hw)⟩

end Private
end VASS.Ordinary.Raw.Terminal.Outer
