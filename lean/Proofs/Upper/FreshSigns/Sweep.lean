import Proofs.Upper.FreshSigns.Signs

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L s h U M B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F : Journey d} {H K : Space d} {J V W : Finset (Fin d)} {i : Fin d}
  {A : Middle d} {C : Chunk d} {t : List (Chunk d)}

namespace Fresh

def Along (G : List (Arc d)) (x : Config d) (w : List (Arc d)) (H : Space d) (L : ℕ) :=
  ∀ u v y, w = u ++ v → Run G x u y → Level H (L+L*L) y.stock

theorem Along.initial (hh : Along G x w H L) : Level H (L+L*L) x.stock :=
  hh [] w _ rfl (.nil _)

theorem Along.first (hh : Along G x (u++v) H L) : Along G x u H L := by
  rintro a b y rfl hu
  exact hh a (b++v) y (List.append_assoc ..) hu

theorem Along.second (hh : Along G x (u++v) H L) (hr : Run G x u y) :
    Along G y v H L := by
  rintro a b z rfl ha
  exact hh (u++a) b z (List.append_assoc ..).symm (hr.append ha)

theorem Hits.after (hh : Along G C.start C.word H L)
    (ht : Hits H J C.waiting L s B) (hc : C.Good G s h U) (hb : B < h) :
    Hits H J C.after L s B := by
  intro i hi
  obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hi
  by_cases he : i ∈ C.waiting
  · obtain ⟨u,v,hu,hs⟩ := hc.hits i (Finset.mem_sdiff.mpr ⟨he,hn⟩)
    have hw := hc.run
    rw [hu] at hw
    obtain ⟨y,hy,_⟩ := hw.cut
    rw [← hy.effect_eq] at hs
    exact ⟨y.stock,hh u v y hu hy,fun j hm => hc.small j hm _ _ _ hu hy,by omega⟩
  obtain ⟨a,ha,hs,hl⟩ := ht _ (Finset.mem_sdiff.mpr ⟨hj,he⟩)
  exact ⟨a,ha,fun j hm => hs _ (hc.progress.1 hm),hl⟩

theorem sweep (hs : SmallSpace H L) (hj : Supported J H) (hb : (d+1)*cut d L s ≤ B)
    (hh : B < h) (ht : Sweep G s h U W x w y t) (hw : W ⊆ J)
    (hl : Along G x w H L) (hp : Hits H J W L s B) : Directions H J B t := by
  induction ht with
  | nil => exact ⟨by simp,by simp,by simp⟩
  | @cons C y w t hc ht ih =>
    have h' := ih (hc.progress.1.trans hw) (hl.second hc.run) (hp.after hl.first hc hh)
    refine ⟨?_,fun _ _ => silent_support hj _,?_⟩
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · exact hw
      exact h'.sets _ hA
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · exact signs hs hb hp
      exact h'.signs _ hA

theorem large (hs : SmallSpace H L) (hj : Supported J H) (hb : (d+1)*cut d L s ≤ B)
    (hh : B < h) (ht : Sweep G s h U W x w y t) (hw : W ⊆ J)
    (hl : Along G x w H L) (he : ¬∃ i ∈ J \ W, x.stock i ≤ B) : Directions H J B t := by
  apply sweep hs hj hb hh ht hw hl
  intro i hi
  refine ⟨x.stock,hl.initial,?_,lt_of_not_ge fun hi' => he ⟨i,hi,hi'⟩⟩
  cases ht with
  | nil => simp
  | cons hc _ => exact hc.entry

end Fresh
end VASS.Ordinary.Raw.Terminal
