import Proofs.Upper.Line.Walk

/-! Linear interpolation for a single block of repetitions. A copy
at either boundary suffices for all intermediate copies, separately
in every coordinate. -/

namespace VASS.Ordinary.Raw.Line

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c a h : List (Arc d)} {cs : List (List (Arc d))}

open Travel

variable {X Y : Row d}

theorem undo (he : ∀ i, Y i = X i + effect w i) (h : Legal S Y (back w)) :
    Legal S X w := by
  have hg := h.reverse
  rw [back_back] at hg
  exact hg.increase (fun i _ => by rw [Pi.add_apply,effect_back,he];omega)

theorem forward (hx : Legal S X (u ++ c)) (hy : Legal S Y (back v ++ back c))
    (he : ∀ i, Y i = X i + effect (u ++ copies c n ++ v) i)
    (hg : ∀ i ∈ S, 0 ≤ effect c i) :
    Legal S X (u ++ copies c n ++ v) := by
  obtain ⟨hu,hc⟩ := legal_cut hx
  have hv : Legal S (X + effect (u ++ copies c n)) v := by
    apply undo _ (legal_cut hy).1
    intro j
    rw [he,effect_append,Pi.add_apply,add_assoc]
  exact (hu.append (hc.copies hg n)).append hv

theorem interpolate (hx : Legal S X (u ++ c)) (hy : Legal S Y (back v ++ back c))
    (he : ∀ i, Y i = X i + effect (u ++ copies c n ++ v) i) :
    Legal S X (u ++ copies c n ++ v) := by
  intro a b h i hi
  have hx' : Legal {i} X (u ++ c) := fun _ _ e _ hj =>
    hx _ _ e _ ((Finset.mem_singleton.mp hj).symm ▸ hi)
  have hy' : Legal {i} Y (back v ++ back c) := fun _ _ e _ hj =>
    hy _ _ e _ ((Finset.mem_singleton.mp hj).symm ▸ hi)
  by_cases hh : 0 ≤ effect c i
  · exact forward hx' hy' he (by simpa using hh) a b h i (Finset.mem_singleton_self _)
  have hrev : Legal {i} Y (back (u ++ copies c n ++ v)) := by
    rw [back_append,back_append,back_copies,← List.append_assoc]
    apply forward hy'
    · rwa [back_back,back_back]
    · intro j
      rw [he]
      simp only [effect_append,effect_copies,effect_back,mul_neg]
      omega
    · simpa using le_of_not_ge hh
  exact undo he hrev a b h i (Finset.mem_singleton_self _)

theorem run_of (hw : Walk G x.pc w y.pc)
    (he : ∀ i, stocks y i = stocks x i + effect w i)
    (h : Legal Finset.univ (stocks x) w) : Run G x w y := by
  obtain ⟨z,hz,hp⟩ := execute hw rfl h
  have hy : z = y := by
    apply Config.eq hp
    intro j
    exact Int.ofNat_inj.mp ((hz.effect_eq j).trans (he j).symm)
  exact hy ▸ hz

end VASS.Ordinary.Raw.Line
