import Proofs.Upper.Native.Reading

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}

def adjust (F : Finset (Fin d)) (x : Row d) (i : Fin d) (b : ℤ) : Row d :=
  fun j => if j = i then if j ∈ F then min (x j) b else b else x j

theorem inside_insert (F : Finset (Fin d)) (x y : Row d) (i : Fin d) (B : ℕ) (z : ℤ)
    (w : List (Arc d)) :
    Inside (insert i F) (adjust F x i (B+z)) (adjust F y i (B-z)) w ↔
      Inside F x y w ∧ effect w i = 0 ∧ FitsStore B i z w := by
  constructor
  · rintro ⟨hz,hb⟩
    refine ⟨⟨fun _ h => hz _ (Finset.mem_insert_of_mem h),?_⟩,hz i (Finset.mem_insert_self ..),?_⟩
    · intro u v he j hj
      have h := hb _ _ he j (Finset.mem_insert_of_mem hj)
      by_cases ht : j = i
      · subst j
        simp only [adjust,if_pos hj,ite_true] at h
        omega
      · simpa [adjust,ht] using h
    · intro u v he
      have h := hb _ _ he i (Finset.mem_insert_self ..)
      by_cases hi : i ∈ F <;> simp [adjust,hi] at h <;> omega
  · rintro ⟨⟨hz,hb⟩,he,hf⟩
    constructor
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact he
      · exact hz _ hj
    · intro u v h j hj
      by_cases ht : j = i
      · subst j
        have hc := hf _ _ h
        by_cases hi : i ∈ F
        · have hm := hb _ _ h i hi
          simp [adjust,hi];omega
        · simp [adjust,hi];omega
      · simpa [adjust,ht] using hb _ _ h j ((Finset.mem_insert.mp hj).resolve_left ht)

theorem Mirrors.store (h : Mirrors G (Store.control B p) H q F x y) (i : Fin d) :
    Mirrors (Store.product G (Eliminate.unit i) B) p H q (insert i F)
      (adjust F x i (B+Store.value B p)) (adjust F y i (B-Store.value B p)) := by
  constructor
  · intro w hw
    obtain ⟨hf,he⟩ := fit_product hw
    have hs : Store.product G (Eliminate.unit i) B ⊆ Store.product G (Eliminate.unit i) B :=
      List.Subset.refl _
    obtain ⟨v,hv,hi,hc⟩ := h.project _ (Store.project_walk hs hw)
    have ht := hc.trans (changes_project B w)
    exact ⟨_,hv,(inside_insert ..).mpr ⟨hi,by rw [changes_effect ht];omega,hf.transfer ht⟩,ht⟩
  · intro v hv hi
    obtain ⟨hs,he,hf⟩ := (inside_insert ..).mp hi
    obtain ⟨w,hw,ht⟩ := h.lift _ hv hs
    obtain ⟨u,hu,he'⟩ := make_product hw i (hf.transfer ht)
    rw [changes_effect ht,he,add_zero,Store.pack_back] at hu
    exact ⟨u,hu,he'.trans ht⟩

end VASS.Ordinary.Travel
