import Statements.LicensedStops
import Proofs.Upper.ResidueStops.Reference

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d n k p q r l L M V h s U B E D S T N : ℕ} {G w u v : List (Arc d)}
    {x y z : Config d} {J W K F : Finset (Fin d)} {A : Chunk d} {a : Arc d}
    {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}
    {Z : MovementPlan d} {m : List (MovementPlan d)} {cs : List (Chunk d)}

theorem SiteAt.guard {k : Fin A.word.length} (hy : SiteAt G A L h k Y)
    (ht : T ≤ h) : GuardedAt A T (A.word.take (k.val+1)) Y := by
  obtain ⟨z,hz,_,hm⟩ := hy.cut
  intro i hi hn
  refine ⟨?_,?_⟩
  · by_contra h'
    exact hn ((hy.hit _ (Finset.mem_sdiff.mpr ⟨hi,h'⟩)).mono ht)
  · rw [hm]
    exact hz.effect_eq i

theorem AtCuts.sites (h : AtCuts G A L T l r t) :
    ∀ Y ∈ t, Y.Ready L ∧ Y.graph ⊆ G ∧ Y.test = A.waiting := by
  induction h with
  | nil => simp
  | cons _ _ hy _ ih =>
    intro Y hY
    rcases List.mem_cons.mp hY with rfl | e
    · exact ⟨hy.ready,hy.graph,hy.test⟩
    exact ih _ e

theorem AtCuts.stops (h₀ : AtCuts G A L h l r t) (hw : Run G A.start A.word A.finish)
    (hx : Run G A.start (A.word.take l) x) (ht : T ≤ h) :
    Register.Stops G x.pc (A.word.drop l) A.finish.pc t
      (fun v => GuardedAt A T (A.word.take l ++ v)) := by
  induction h₀ generalizing x with
  | @nil l r _ =>
    rw [← List.take_append_drop l A.word] at hw
    exact .walk (hw.cut_unique hx).walk
  | @cons l r k Y t hl _ hy _ ih =>
    obtain ⟨z,hz,hp,_⟩ := hy.cut
    have h' : A.word.take l <+: A.word.take (k.val+1) := by
      simpa only [List.take_take,min_eq_left (hl.trans (Nat.le_succ _))]
        using List.take_prefix l (A.word.take (k.val+1))
    obtain ⟨u,hu⟩ := h'
    have he : A.word.drop l = u ++ A.word.drop (k.val+1) := by
      apply List.append_cancel_left (as := A.word.take l)
      rw [← List.append_assoc,hu,List.take_append_drop,List.take_append_drop]
    have hk := ih hz
    rw [← hu] at hz
    rw [he]
    change Register.Stops _ _ _ _ ([] ++ Y::t) _
    apply (Register.Stops.walk (hz.cut_unique hx).walk).append
    apply Register.Stops.stop hp
    · rw [List.append_nil,hu]
      exact hy.guard ht
    · simpa only [← List.append_assoc,hu] using hk

end VASS.Ordinary.Raw.Terminal
