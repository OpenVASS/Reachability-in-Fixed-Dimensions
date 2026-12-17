import Proofs.Upper.MiddleList.Index

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


variable {l r P D : ℕ} {A : Middle d} {T : Track d l} {C : Spine d l r}
  {js : List (Journey d)} {bs : List (Arc d)}

theorem control_end {p q : ℕ} (h : Walk F.graph p w q)
    (hp : F.instanceOf.control p) : F.instanceOf.control q := by
  induction h with
  | nil => exact hp
  | cons ha _ ih => exact ih (.inr (.inr ⟨_,ha,.inr rfl⟩))

theorem strong_middle (hs : F.instanceOf.stronglyConnected) (h : Run F.graph x w y)
    (he : w ≠ []) : (Journey.mk F.graph w x y).instanceOf.stronglyConnected := by
  have hp : F.instanceOf.control x.pc := by
    cases w with
    | nil => contradiction
    | cons a t =>
      obtain ⟨hp,ha,_⟩ := Walk.cons_iff.mp h.walk
      exact .inr (.inr ⟨_,ha,.inl hp⟩)
  have hc : ∀ p, (Journey.mk F.graph w x y).instanceOf.control p → F.instanceOf.control p := by
    rintro p (rfl|rfl|hm)
    · exact hp
    · exact control_end h.walk hp
    · exact .inr (.inr hm)
  exact fun p q h₁ h₂ => hs p q (hc _ h₁) (hc _ h₂)

/-- Count visits using the length of the original graph. The
component size and update bound alone pay for each visit. -/
theorem CoreData.track (hc : CoreData F A H L) (he : cycleSpace A.core.graph = H)
    (hP : LocalBound F P) :
    ∃ l, ∃ T : Track d l, l ≤ F.graph.length+1 ∧
      T.Realizes F.graph A.first A.middle A.last H P := by
  obtain ⟨js,bs,hr⟩ := component_split _ _ _ _ hc.used.run
  obtain ⟨l,T,ht⟩ := Track.index hr.itinerary hr.bridges
  have hj := ht.enum
  subst js
  have hs (k : Fin l) := hr.slots _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
  have hv (k : Fin l) := (hs k).sub.trans hc.sub
  have hl := hr.count.trans (Nat.succ_le_succ
    (clamp_length (List.nodup_dedup _) hc.sub))
  have hp := hr.length
  rw [List.length_ofFn] at hp hl
  exact ⟨l,T,hl,by omega,⟨bs,hr.itinerary,hr.bridges.trans hc.sub⟩,ht.first,ht.last,
    ht.start,fun k => (hs k).run,fun k => (hs k).strong,hv,fun k => hP.2 _ hc.sub _ (hs k),
    fun k _ ha => hP.1 _ (hv k ha),fun k => (ht.cross k).mono hc.sub,ht.short,
    (entire_span hr (fun _ h => List.mem_dedup.mp h)).trans he⟩

theorem middle_list : MiddleList := by
  intro d F A H L hf hc hu he hn
  constructor
  · intro P hP
    obtain ⟨l,T,hl,ht⟩ := hc.track he hP
    exact ⟨l,T,hl.trans (Nat.succ_le_succ hf.length),ht⟩
  · intro hs
    let Z : Journey d := ⟨F.graph,A.middle,A.first,A.last⟩
    have hw : Run F.graph A.first A.middle A.last := hc.used.run.mono hc.sub
    have ht := Track.singleton F.graph Z
    refine ⟨_,Nat.zero_lt_one,⟨[],?_,List.nil_subset _⟩,ht.first,ht.last,ht.start,
      fun _ => hw,fun _ => strong_middle hs hw hn,fun _ => List.Subset.refl _,
      fun _ => hf.length,fun _ => hf.updates,ht.cross,ht.short,?_⟩
    · rw [ht.enum]
      exact .last _
    apply le_antisymm
    · exact iSup_le (fun _ => hu)
    · rw [← he]
      exact (cycleSpace_mono hc.sub).trans
        (le_iSup (fun k => cycleSpace ((Track.one Z).visit k).graph) 0)

end VASS.Ordinary.Raw.Terminal
