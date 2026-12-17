import Proofs.Upper.SharedPeaks.Across

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

theorem Permitted.guard (hy : Permitted G A M h k Y) (ht : T ≤ h)
    (hc : Share.Complete G A.waiting A.start.pc (marking A.start) D T (A.word.take k) w) :
    GuardedAt A T w Y := by
  intro i hi hn
  have h' := Share.mem.mpr ⟨hi,hn⟩
  refine ⟨?_,?_⟩
  · by_contra hno
    exact hc.all i h' ((hy.2.2.2.2 i (Finset.mem_sdiff.mpr ⟨hi,hno⟩)).lower ht)
  · obtain ⟨z,hz,_,he⟩ := hy.2.2.2.1
    rw [he,hc.same i h']
    exact hz.effect_eq i

namespace AtPeaks

theorem sites (h : AtPeaks G A M T a b t) :
    ∀ Y ∈ t, Y.Ready M ∧ Y.graph ⊆ G ∧ Y.test = A.waiting := by
  induction h with
  | nil => simp
  | cons _ _ h _ ih =>
    intro Y hY
    rcases List.mem_cons.mp hY with rfl | e
    · exact ⟨h.1,h.2.1,h.2.2.1⟩
    exact ih _ e

theorem trace (h₀ : AtPeaks G A M h a b t) (hr : Run G A.start A.word A.finish)
    (hd : 0 < D) (ht : T ≤ h) (hx : Run G A.start (A.word.take a) x)
    (hc : Share.Complete G A.waiting A.start.pc (marking A.start) D T (A.word.take a) w) :
    ∃ v, Register.Stops G x.pc v A.finish.pc t (fun g => GuardedAt A T (w++g)) ∧
      Share.Follows A.waiting (marking A.start) D T A.word (w++v) := by
  induction h₀ generalizing w x with
  | @nil a b _ =>
    rw [← List.take_append_drop a A.word] at hr ⊢
    refine ⟨_,.walk (hr.cut_unique hx).walk,?_⟩
    exact hc.trail (actual hr (fun _ _ => rfl))
  | @cons a b k Y t hak _ hy _ ih =>
    obtain ⟨z,hz,hp,_⟩ := hy.2.2.2.1
    have hsub : A.word.take a <+: A.word.take k := by
      simpa only [List.take_take,min_eq_left hak] using List.take_prefix a (A.word.take k)
    obtain ⟨f,hf⟩ := hsub
    have h' := hz
    rw [← hf] at h'
    obtain ⟨g,hg,hg'⟩ := Share.across hc hd hx.walk (h'.cut_unique hx).walk
      (actual h' (fun _ _ => rfl))
    rw [hf] at hg'
    obtain ⟨v,hv,hv'⟩ := ih hz hg'
    refine ⟨g++v,?_,by rwa [← List.append_assoc]⟩
    change Register.Stops _ _ _ _ ([] ++ Y::t) _
    apply (Register.Stops.walk hg).append
    apply Register.Stops.stop hp
    · rw [List.append_nil]
      exact hy.guard ht hg'
    · simpa only [List.append_assoc] using hv

end AtPeaks
end VASS.Ordinary.Raw.Terminal
