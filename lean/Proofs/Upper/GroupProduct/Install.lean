import Proofs.Upper.GroupProduct.Transmission

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping

variable {d M E B Q : ℕ} {W : Journey d} {f : Row d} {H K : Space d}
    {G G' w : List (Arc d)} {p : ℕ}
variable {r : Representatives d} {T : Stock d → ℤ → Stock d} {N : ℕ} {u : Row d}

theorem Priced.aligned (h : W.Priced H f E B) (hs : SmallSpace H M)
    (hu : Active H u) (ha : Aligned H u f) (hn : PriceBound u N) :
    CycleNonnegative W.graph u ∧
    Store.InBox W.graph u (readingSize d M N E B) W.start W.word := by
  obtain ⟨h₁,h₂⟩ := common_reading H f u M N E B hs hu ha hn h.size
  refine ⟨?_,fun v w y e hr => h₂ _ (h.levels v w y e hr) (h.box v w y e hr)⟩
  intro v hv
  have hp : 0 ≤ evaluate f (liftRow (effect v)) := by
    rw [evaluate_lift]
    exact_mod_cast (show 0 ≤ charge f (effect v) from h.sign v hv)
  have he := h₁ _ (h.space ⟨v,hv,rfl⟩) hp
  rw [evaluate_lift] at he
  change 0 ≤ charge u (effect v)
  exact_mod_cast he

theorem Rated.install (h : W.Rated H r f E B) (hs : SmallSpace H M)
    (hu : Active H u) (ha : Aligned H u f) (hn : PriceBound u N)
    (ht : Exact H u T) (hr : ∀ E Q a z, Within a E → z.natAbs ≤ Q →
      Within (T a z) (representativeSize d M N E Q)) :
    W.Installed H r u (readingSize d M N E B)
      (representativeSize d M N E (readingSize d M N E B)) T := by
  obtain ⟨hsg,hb⟩ := h.priced.aligned hs hu ha hn
  have he := hb _ [] W.finish (List.append_nil _).symm h.run
  refine ⟨⟨hsg,hb,Store.forward h.run hb,wall H u,hu.wall_lt,
      fun _ h => (mem_wall.mp h).2,?_⟩,Store.length_bound ..,ht.levels hr h.levels _,
    ht.lift h.entry hb.start,ht.lift (h.levels.run h.entry h.run) he,
    Store.injective_components _ _ hsg _,?_⟩
  · intro G hg p v hv
    have hz : charge u (effect v) = 0 := Store.cycle_zero hg hv
    have hm := effects_closed h.priced.space (Store.project_walk hg hv)
    rw [Store.projection] at hm
    exact mem_wall.mpr ⟨hm,by rw [evaluate_lift,hz,Int.cast_zero]⟩
  · intro x w y hw
    exact MultiStore.down_run (G := W.graph) (fs := [u]) (B := readingSize d M N E B)
      (List.Subset.refl _) hw

end VASS.Ordinary.Journey
