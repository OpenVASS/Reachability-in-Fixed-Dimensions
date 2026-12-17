import Proofs.Upper.StoredLabels.Return
import Proofs.Upper.StoredPools.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B U M p q n : ℕ} {G H w u v r c t : List (Arc d)} {x y z : Config d}
    {W F : Finset (Fin d)} {cs : List (List (Arc d))} {f : ℕ → ℕ}

namespace StoredVisit

theorem whole (hw : Walk H p w p) (hs : H ⊆ w) (x y : Config d)
    (hx : x.pc = p) (hy : y.pc = p) :
    (Journey.instanceOf ⟨H,w,x,y⟩).stronglyConnected := by
  have ha (i) (hi : (Journey.instanceOf ⟨H,w,x,y⟩).control i) :
      i ∈ w.map Arc.src ++ [p] := by
    change i = x.pc ∨ i = y.pc ∨ (∃ a ∈ H, i = a.src ∨ i = a.dst) at hi
    rw [hx,hy] at hi
    rcases hi with rfl | rfl | ⟨a,ha,rfl | rfl⟩
    · exact hw.start
    · exact hw.start
    · exact List.mem_append_left _ (List.mem_map_of_mem (hs ha))
    · exact Euler.ends hw (hs ha)
  intro i j hi hj
  obtain ⟨_,h⟩ := (hw.component (ha i hi) (ha j hj)).1
  exact h.transitive

/-- The support of a whole traversal suffices for extracting
bounded blocks. No bound on the length of the traversal is needed. -/
theorem support {X : Row d} (hw : Walk H p w p) (ha : Legal F X w)
    (hl : H.length ≤ M) (hp : ∀ a ∈ H, Travel.relabel f a ∈ G)
    (hz : ∀ q b, Walk H q b q → Restores F b) (hv : BoundUpdates G V)
    (hc : Walk H q c q) (hs : c ⊆ w) (hr : Restores W c) :
    Committed G W F (f p) X (visitCap d M V) (liftRow (effect c)) := by
  let K := w.dedup
  have h₁ : K ⊆ w := fun _ e => List.mem_dedup.mp e
  have h₂ : w ⊆ K := fun _ e => List.mem_dedup.mpr e
  have hg := h₁.trans hw.subset
  have hk := restrict_walk hw h₂
  have hv' : BoundUpdates K V := fun a e => hv (Travel.relabel f a) (hp _ (hg e))
  obtain ⟨x,y,hx,hy,hu,he,_⟩ := paid hk hv' ha 0
  let J : Journey d := ⟨K,w,x,y⟩
  have hJ : StoredVisit G F f J M :=
    ⟨hu,h₁,whole hk h₁ x y hx hy,(clamp_length (List.nodup_dedup _) hg).trans hl,
      fun _ e => hp _ (hg e),fun _ _ h => hz _ _ (h.mono hg)⟩
  obtain ⟨bs,hb,ht⟩ := (restrict_walk hc (hs.trans h₂)).blocks hJ.length hv' hr
  rw [effect_perm hb]
  apply Pool.flatten
  intro b e
  have hb' := hJ.backed (ht b e)
  change Backed G W F (f x.pc) (marking x) _ _ at hb'
  rw [hx] at hb'
  obtain ⟨l,h₃,h₄,h₅⟩ := hb'
  refine ⟨_,h₃,h₄,fun k => ?_⟩
  obtain ⟨a,b,hr',hm,hn⟩ := h₅ k
  exact ⟨_,_,{hr' with legal := hr'.legal.increase (fun i hi => (he i hi).le)},hm,hn⟩

end StoredVisit
end VASS.Ordinary.Raw.Terminal
