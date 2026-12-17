import Proofs.Upper.StoredLabels.Commit
import Statements.StoredLabels

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B U M p q n : ℕ} {G H w u v r c t : List (Arc d)} {x y z : Config d}
    {W F : Finset (Fin d)} {cs : List (List (Arc d))} {f : ℕ → ℕ}

namespace CutStock

theorem state (hw : Run H x t y) (a : ℕ) : ∃ z, Run H x (t.take a) z := by
  rw [← List.take_append_drop a t] at hw
  obtain ⟨z,h,_⟩ := hw.cut
  exact ⟨z,h⟩

theorem segment (hx : Run H x (t.take p) y) (hz : Run H x (t.take q) z) (h : p ≤ q) :
    ∃ b, Run H y b z := by
  have ht : t.take p <+: t.take q := by
    simpa only [List.take_take,min_eq_left h] using List.take_prefix p (t.take q)
  obtain ⟨b,hb⟩ := ht
  rw [← hb] at hz
  exact ⟨b,hz.cut_unique hx⟩

theorem arrival (hw : Run H x (t.take (n+1)) y) (hn : n < t.length) :
    y.pc ∈ H.map Arc.dst := by
  rw [List.take_succ_eq_append_getElem hn] at hw
  obtain ⟨_,_,h⟩ := hw.cut
  cases h with
  | cons ha hf hr =>
    cases hr
    rw [hf.2.1]
    exact List.mem_map_of_mem ha

theorem labels (H : List (Arc d)) (hl : H.length ≤ M)
    (s : Fin L → Config d) (hw : ∀ k, Run H x (t.take (k.val+1)) (s k)) :
    ∃ τ : Fin L → Fin (M+1), ∀ u v, u < v → v.val < t.length → τ u = τ v →
      (s u).pc = (s v).pc := by
  have hh : (H.map Arc.dst).length ≤ M := by simpa using hl
  refine ⟨fun k => ⟨(H.map Arc.dst).idxOf (s k).pc, Nat.lt_succ_of_le
    (List.idxOf_le_length.trans hh)⟩,?_⟩
  intro u v huv hv he
  exact (List.idxOf_inj (arrival (hw u) (Nat.lt_trans huv hv))).mp (congrArg Fin.val he)

end CutStock
end VASS.Ordinary.Raw.Terminal
