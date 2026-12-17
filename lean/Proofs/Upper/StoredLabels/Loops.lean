import Proofs.Upper.ProjectedStack.Theorem
import Proofs.Upper.PoolRoute.Theorem

namespace VASS.Ordinary.MultiStore

theorem rigid {d B p q : ℕ} {G w : List (Arc d)} {fs : List (Row d)}
    (h : Walk (graph G B fs) p w q) (he : control B fs p = control B fs q)
    (hz : ∀ f ∈ fs, cost f w = 0) : p = q := by
  induction fs generalizing p q w with
  | nil => exact he
  | cons f fs ih =>
    rw [graph] at h
    apply Store.ext (B := B)
    · apply ih (Store.project_walk (List.Subset.refl _) h) he
      intro b hb
      rw [cost,Store.projection]
      exact hz b (List.mem_cons_of_mem _ hb)
    · rw [Store.store_cost (List.Subset.refl _) h,hz f List.mem_cons_self,add_zero]

end VASS.Ordinary.MultiStore

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B U M p q n : ℕ} {G H w u v r c t : List (Arc d)} {x y z : Config d}
    {W F : Finset (Fin d)} {cs : List (List (Arc d))} {f : ℕ → ℕ}

namespace Pops

private theorem nil_eq (h : Walk G p [] q) : p = q := by cases h; rfl

/-- Deleting a return in the projected stack deletes a closed
subwalk in any lift storing a subset of the waiting coordinates. -/
theorem relift (h : Pops G W x M w cs r) (hw : Walk H p t q)
    (he : t.map (Travel.relabel f) = w)
    (hs : ∀ a ∈ H, Travel.relabel f a ∈ G)
    (hl : ∀ p q b, Walk H p b q → f p = f q → Restores W b → p = q) :
    (∃ a, Walk H p a q ∧ a.map (Travel.relabel f) = r) ∧
    ∀ c, cs.getLast? = some c → ∃ b, Walk H q b q ∧ b.map (Travel.relabel f) = c := by
  induction h generalizing q t with
  | nil => exact ⟨⟨_,hw,he⟩,by simp⟩
  | @push w cs r u c a h e _ _ _ hc ih =>
    obtain ⟨s,t,rfl,hs',ht⟩ := List.map_eq_append_iff.mp he
    obtain ⟨k,h₁,h₂⟩ := hw.cut
    obtain ⟨a',ha,h₃⟩ := (ih h₁ hs').1
    have hm : (a'++t).map (Travel.relabel f) = u++c := by rw [List.map_append,h₃,ht,e]
    obtain ⟨i,j,hij,hi,hj⟩ := List.map_eq_append_iff.mp hm
    have hw' := ha.append h₂
    rw [hij] at hw'
    obtain ⟨m,hu,hv⟩ := hw'.cut
    have hz : Restores W j := by
      intro l h'
      rw [← effect_relabel f,hj]
      exact hc.zero _ h'
    have hdest : f q = a.dst := by
      have h' := h₂.map f _ hs (fun _ => rfl) (fun _ => rfl)
      rw [ht] at h'
      have h'' := (Walk.cons_iff.mp h').2.2
      exact (nil_eq h'').symm
    have hsame : f m = f q := by
      have h' := hv.map f _ hs (fun _ => rfl) (fun _ => rfl)
      rw [hj] at h'
      have h'' := hc.trace
      cases c with
      | nil => exact nil_eq h'
      | cons =>
        rw [hdest]
        exact (Walk.cons_iff.mp h').1.trans (Walk.cons_iff.mp h'').1.symm
    obtain rfl := hl _ _ _ hv hsame hz
    refine ⟨⟨_,hu,hi⟩,?_⟩
    intro b hb
    rw [List.getLast?_concat] at hb
    exact ⟨_,hv,hj.trans (Option.some.inj hb)⟩

end Pops
end VASS.Ordinary.Raw.Terminal
