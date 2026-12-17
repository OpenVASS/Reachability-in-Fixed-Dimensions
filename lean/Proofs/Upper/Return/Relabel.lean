import Proofs.Upper.Return.Actual
import Proofs.Upper.MultiStore.Correct

namespace VASS.Ordinary.Travel

variable {d p q V L A M B : ℕ} {G H w u v : List (Arc d)} {S F U : Finset (Fin d)}
    {x : Row d} {D : Lift d} {z y : Config d}

variable {f : ℕ → ℕ} {fs : List (Row d)}

theorem effect_relabel (f : ℕ → ℕ) (w : List (Arc d)) :
    effect (w.map (relabel f)) = effect w := by
  funext i
  simp only [effect,List.map_map];rfl

theorem relabel_legal : Legal S x (w.map (relabel f)) ↔ Legal S x w := by
  constructor
  · intro h u v he
    have ht := h _ _ (by rw [he,List.map_append] :
      w.map (relabel f) = u.map (relabel f) ++ v.map (relabel f))
    rwa [effect_relabel] at ht
  · intro h a b he
    obtain ⟨u,v,hv,rfl,rfl⟩ := List.map_eq_append_iff.mp he
    rw [effect_relabel];exact h u v hv

theorem relabel_hit {i : Fin d} :
    Reaches x (w.map (relabel f)) i B ↔ Reaches x w i B := by
  constructor
  · rintro ⟨a,b,he,h⟩
    obtain ⟨u,v,hv,rfl,rfl⟩ := List.map_eq_append_iff.mp he
    rw [effect_relabel] at h;exact ⟨u,v,hv,h⟩
  · rintro ⟨a,b,he,h⟩
    exact ⟨a.map (relabel f),b.map (relabel f),by rw [he,List.map_append],
      by rw [effect_relabel];exact h⟩

theorem control_lift (h : ∀ a ∈ fs, (Linear.read a z.stock).natAbs ≤ B) :
    MultiStore.control B fs (MultiStore.lift B z fs).pc = z.pc := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    simp only [MultiStore.lift,MultiStore.control,Store.liftConfig,Function.comp_apply,
      MultiStore.stock_lift,Store.control_pack _ (h a List.mem_cons_self)]
    exact ih fun _ e => h _ (List.mem_cons_of_mem _ e)

theorem lift_pc (he : z.pc = y.pc)
    (h : ∀ a ∈ fs, Linear.read a z.stock = Linear.read a y.stock) :
    (MultiStore.lift B z fs).pc = (MultiStore.lift B y fs).pc := by
  induction fs with
  | nil => exact he
  | cons a fs ih =>
    have hi := ih fun _ e => h _ (List.mem_cons_of_mem _ e)
    simp only [MultiStore.lift,Store.liftConfig,MultiStore.stock_lift,h a List.mem_cons_self,hi]

theorem restrict_walk (h : Walk G p w q) (hs : w ⊆ H) : Walk H p w q := by
  induction h with
  | nil => exact .nil _
  | cons _ _ ih => exact .cons (List.cons_subset.mp hs).1 (ih (List.cons_subset.mp hs).2)

theorem rooted (h : Walk G p w q) (hs : G ⊆ w) : Rooted G p := by
  intro a ha
  obtain ⟨u,_,_,hu,_⟩ := h.at_source (hs ha)
  exact ⟨u,hu⟩

end VASS.Ordinary.Travel
