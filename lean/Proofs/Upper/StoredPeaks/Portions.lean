import Statements.StoredPeaks
import Proofs.Upper.StoredChunk.Project
import Proofs.Upper.SelectionWord.Theorem

/-! A placed release decomposition records exact cut positions.
Retain those positions when passing to peak sites. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {a b T : ℕ} {P : Portion d} {ps : List (Portion d)} {Y : Site d}
  {t m : List (Site d)} {Z : Journey d}

theorem Placement.peaks (hp : Placement G A.waiting F M x w y t)
    (hu : Run G A.start u x) (he : A.word = (u++w)++v)
    (hr : ∀ i ∈ A.waiting \ F, Raised G A.waiting A.start.pc (marking A.start) T u i) :
    AtPeaks G A M T u.length (u++w).length t := by
  induction hp generalizing u with
  | nil => exact .nil (by simp)
  | @edge x y z e w t ha hf _ ih =>
    have hy := hu.append (Run.single ha hf)
    have he' : A.word = ((u++[e])++w)++v := by
      rw [List.append_assoc u [e],List.singleton_append,he]
    have h := ih hy he' (fun i hi => (hr i hi).append _)
    rw [List.append_assoc u [e],List.singleton_append] at h
    exact h.sub (by simp) le_rfl
  | @stop x y w Y t hy hg hw hf hp ho _ ih =>
    have hU : A.word.take u.length = u := by rw [he,List.append_assoc,List.take_left]
    refine .cons le_rfl (by simp) ⟨hy,hg,hw,⟨x,by rwa [hU],hp,ho⟩,?_⟩ (ih hu he hr)
    rw [hf,hU]
    exact hr

theorem Portion.Valid.peaks (hp : P.Valid G B) (hu : Run G A.start u x)
    (hx : Run G x P.word y) (hy : y.pc = P.finish) (he : marking x = P.old)
    (hr : ∀ i ∈ A.waiting \ P.guard, Raised G A.waiting A.start.pc (marking A.start) T u i) :
    ∀ i ∈ A.waiting \ P.keep, Raised G A.waiting A.start.pc (marking A.start) T (u++P.word) i := by
  intro i hi
  obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hi
  by_cases hg : i ∈ P.guard
  · have H : Walk G A.start.pc (u++P.word) P.finish := by
      rw [← hy]
      exact (hu.append hx).walk
    have hs : marking A.start + effect (u++P.word) = P.exit := by
      funext j
      rw [Pi.add_apply,effect_append,← add_assoc]
      have hz : marking A.start j + effect u j = P.old j := (hu.effect_eq j).symm.trans
        (congrFun he j)
      rw [hz]
      rfl
    refine .circuit (F := P.guard) H hp.loop (by rw [hs]; exact hp.safe) ?_
      (fun j hj => (hr j hj).append _) (.inl (hp.gain i (Finset.mem_sdiff.mpr ⟨hg,hn⟩)))
    intro j hj
    by_cases hm : j ∈ P.keep
    · exact (hp.flat j hm).ge
    exact (hp.gain j (Finset.mem_sdiff.mpr ⟨hj,hm⟩)).le
  exact (hr i (Finset.mem_sdiff.mpr ⟨hw,hg⟩)).append _

theorem Portions.peaks (hp : Portions G B p q α w W F ps) (ht : Placed G A.waiting M ps t)
    (hu : Run G A.start u x) (hx : x.pc = p) (he : marking x = α)
    (heq : A.word = (u++w)++v)
    (hr : ∀ i ∈ A.waiting \ W, Raised G A.waiting A.start.pc (marking A.start) T u i) :
    AtPeaks G A M T u.length (u++w).length t := by
  induction hp generalizing u x t with
  | nil => cases ht; exact .nil (by simp)
  | @cons P ps q w F hp _ ih =>
    cases ht with
    | @cons _ x' y' _ l t hs hf ho hl ht =>
      have h₀ : x = x' := by
        have hp := hx.trans hs.symm
        have hm : x.stock = x'.stock := by
          funext i
          exact Int.ofNat_inj.mp (congrFun (he.trans ho.symm) i)
        cases x
        cases x'
        simp_all only
      subst x'
      have hu' := hu.append hl.run
      have hy : marking y' = P.exit := by
        funext i
        exact (hl.run.effect_eq i).trans (congrArg (· + effect P.word i) (congrFun he i))
      have h₁ := hl.peaks hu (v := w++v) (by simpa only [List.append_assoc] using heq) hr
      have h₂ := ih ht hu' hf hy (by rwa [List.append_assoc u P.word]) (hp.peaks hu hl.run hf he hr)
      rw [List.append_assoc u P.word] at h₂
      exact h₁.append h₂

theorem Staged.peaks (hs : Staged G A M t) (T : ℕ) : AtPeaks G A M T 0 A.word.length t := by
  obtain ⟨B,K,ps,hp,ht⟩ := hs
  exact hp.peaks ht (u := []) (v := []) (.nil _) rfl rfl (by simp) (by simp)

end VASS.Ordinary.Raw.Terminal
