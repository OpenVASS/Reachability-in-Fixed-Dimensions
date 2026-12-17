import Proofs.Upper.Minima.Partition

namespace VASS.Ordinary.Raw.Minimum

open GuardMap
variable {d p q r k b L M N B R a t : ℕ} {G H W w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d} {g : Fin d → Fin d} {h : Fin d → ℕ}
    {C : Fin k → List (Arc d)}

theorem separated (hf : f.Sound G) (hc : Catalogue G C)
    (hp : Partition G f.index (weights C)) (hw : f.weight = weights C) :
    Separated (G.map f.edge) := by
  rintro i j hi ⟨a,b,ha,_,he⟩
  have hj : ∃ w, SimpleCycle (G.map f.edge) w ∧ effect w j ≠ 0 := by
    obtain ⟨w,hw',ht⟩ := hi
    refine ⟨_,hw',fun h => ?_⟩
    have hh := he w hw'
    rw [h,mul_zero] at hh
    exact mul_ne_zero (by omega : (a : ℤ) ≠ 0) ht hh
  obtain ⟨hi,hi'⟩ := nonzero hf hc hi
  obtain ⟨hj,hj'⟩ := nonzero hf hc hj
  have e (w) (h : SimpleCycle G w) :
      (a : ℤ)*((weights C i : ℤ)*effect w i) =
      (b : ℤ)*((weights C j : ℤ)*effect w j) := by
    obtain ⟨_,h'⟩ := h.1
    have e₁ := closed hf h' i
    have e₂ := closed hf h' j
    rw [hi,hw] at e₁
    rw [hj,hw] at e₂
    rw [← e₁,← e₂]
    exact he _ ((simple _ h'.subset).mpr h)
  have hab : a = b := le_antisymm (abs_le (fun z => e _ (hc.simple z)) hi')
    (abs_le (fun z => (e _ (hc.simple z)).symm) hj')
  subst b
  exact hi.symm.trans ((hp.exact i j (fun w h => mul_left_cancel₀
    (show (a : ℤ) ≠ 0 by omega) (e w h))).trans hj)

theorem Partition.walk (hp : Partition G g h) (hij : g i = g j) (hw : Walk G p w p) :
    (h i : ℤ)*effect w i = (h j : ℤ)*effect w j := by
  obtain ⟨cs,hc,he⟩ := hw.cycles
  rw [effect_perm he]
  clear he
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatten_cons,effect_append,effect_append,mul_add,mul_add,
      hp.agree _ _ hij _ (hc _ List.mem_cons_self),ih (fun u h => hc u (List.mem_cons_of_mem _ h))]

theorem Partition.compare (hp : Partition G g h) (hij : g i = g j)
    (hu : Walk G p u q) (hv : Walk G p v q) (hr : ReachControl G q p) :
    (h i : ℤ)*effect u i - h i*effect v i = (h j : ℤ)*effect u j - h j*effect v j := by
  obtain ⟨w,hw⟩ := hr
  have h₁ := hp.walk hij (hu.append hw)
  have h₂ := hp.walk hij (hv.append hw)
  simp only [effect_append,mul_add] at h₁ h₂
  omega

end VASS.Ordinary.Raw.Minimum
