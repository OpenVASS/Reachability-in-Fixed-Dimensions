import Proofs.Upper.SelectionWord.Inserted

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G K w u v : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}


theorem WordCut.license (ha : A.Good G s h U) (ht : T ≤ h)
    (he : A.word = (u ++ J.word) ++ v)
    (hp : Portions G B A.start.pc J.start.pc (marking A.start) u A.waiting F ps)
    (hj : Slot G J) (hv : Run G J.finish v A.finish)
    (hh : ∀ i ∈ A.waiting, Reaches (marking A.start) (u ++ J.word) i T)
    (hl : Placed G A.waiting M ps l) (hy : Y.Ready M) (hg : Y.graph ⊆ G)
    (hw : Y.test = A.waiting) (hy' : Y.pc = J.finish.pc)
    (hm : Placement G A.waiting ∅ M J.finish v A.finish m) :
    Licensed G A M T (l ++ Y::m) := by
  refine ⟨?_,?_⟩
  · intro Z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hl.sites _ hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨hy,hg,hw⟩
    exact hm.sites _ hz
  intro D S H hd hH
  have free : ∀ w Y, GuardedAt A H (inserted D H ps ++ (J.word ++ w)) Y := by
    intro w Y i hi hn
    rw [← List.append_assoc] at hn
    exact False.elim ((hp.through hd hi (w := J.word) (T := H)
      (fun h => hn (h.early w))).2 ((hh i hi).mono hH))
  have h₁ : Register.Stops G A.start.pc (inserted D H ps) J.start.pc l (GuardedAt A H) := by
    apply Register.Stops.along hl hp
    intro head P tail hp' a b _ Z hz hb i hi hn
    obtain ⟨hk,hz'⟩ := hp.cut hd hp' hi hn
    exact ⟨hz.symm ▸ hk,(hb i).trans hz'.symm⟩
  have h₂ : Register.Stops G J.finish.pc v A.finish.pc (Y::m)
      (fun w => GuardedAt A H (inserted D H ps ++ (J.word ++ w))) := by
    exact .stop hy' (free _ _) (.placed hm fun _ _ _ _ _ _ => free _ _)
  have h₃ : Register.Stops G A.start.pc (inserted D H ps ++ (J.word ++ v))
      A.finish.pc (l ++ Y::m) (GuardedAt A H) := by
    apply h₁.append
    exact (Register.Stops.walk hj.word.walk).append h₂
  obtain ⟨_,_,_,hc⟩ := Register.code h₃ hd S (fun _ => ⟨0,hd⟩)
  rw [List.append_assoc] at he
  have hr := hp.traverse ha he (hH.trans ht) hd (hj.word.walk.append hv.walk)
  refine ⟨_,_,hc.printed,hc.printed.transfer hr,?_,?_⟩
  · intro i
    simp only [hc.printed.same,he,effect_append,add_sub_add_right_eq_sub]
    exact hp.residue D H i
  intro a j b h
  exact GuardedAt.project Register.original (hc.atStop a j b h)

end VASS.Ordinary.Raw.Terminal
