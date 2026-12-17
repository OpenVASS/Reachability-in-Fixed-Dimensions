import Proofs.Upper.PlanarPart.Record

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n L E X T M U B l p r b c N K s h : ℕ} {G w u v : List (Arc d)}
    {W F D : Finset (Fin d)} {x y z : Config d} {A : Chunk d}
    {H : Space d} {t us vs : List (Site d)} {Y : Site d} {i : Fin d}
    {m : Fin n → Stock d} {a : Fin n → ℝ} {α : Stock d}

namespace StockPath

variable {m' : Fin A.word.length → Stock d} {a' : Fin A.word.length → ℝ}

theorem Recorded.direct (h : l ≤ r) (hr : r ≤ A.word.length) (ha : ∀ k, 0 ≤ a' k)
    (he : ∀ k ∈ active a' l r, available G A M T k (rescale m' a' k)) :
    Recorded G A M T m' a' l r (active a' l r).card := by
  induction r, h using Nat.le_induction with
  | base =>
    have h' : active a' l l = ∅ := by ext; simp; omega
    rw [h',Finset.card_empty]
    exact .empty le_rfl rfl
  | succ r h ih =>
    let k : Fin A.word.length := ⟨r,hr⟩
    have hk : k.val = r := rfl
    have hprev := ih (Nat.le_of_succ_le hr) (by
      intro i hi
      obtain ⟨h₁,h₂,h₃⟩ := active_iff.mp hi
      exact he i (active_iff.mpr ⟨h₁,Nat.lt_succ_of_lt h₂,h₃⟩))
    have hstep : pos m' a' (r+1) = pos m' a' r + a' k • m' k := pos_step _ _ k
    by_cases hp : 0 < a' k
    · have heq : active a' l (r+1) = insert k (active a' l r) := by
        ext i
        simp only [Finset.mem_insert,active_iff]
        by_cases e : i = k
        · subst i;simp [hk,h,hp]
        · have ne : i.val ≠ r := fun e' => e (Fin.ext e')
          rw [or_iff_right e,show i.val < r+1 ↔ i.val < r by omega]
      have hne : k ∉ active a' l r := by simp [hk]
      rw [heq,Finset.card_insert_of_notMem hne]
      apply hprev.append
      apply Recorded.single (k := k) (by omega) (by omega)
      rw [chord,hstep,add_sub_cancel_left]
      exact he k (active_iff.mpr ⟨h,by omega,hp⟩)
    have heq : active a' l (r+1) = active a' l r := by
      ext i
      simp only [active_iff]
      by_cases e : i = k
      · subst i;simp [hp]
      have ne : i.val ≠ r := fun e' => e (Fin.ext e')
      rw [show i.val < r+1 ↔ i.val < r by omega]
    rw [heq]
    have hz := le_antisymm (le_of_not_gt hp) (ha k)
    exact hprev.append (.empty (Nat.le_succ _) (by rw [hstep,hz,zero_smul,add_zero]))

theorem Pick.record (h : Pick m' a' (available G A M T) l r N)
    (hl : l ≤ r) (hr : r ≤ A.word.length) (ha : ∀ k, 0 ≤ a' k) :
    Recorded G A M T m' a' l r N := by
  induction h with
  | direct he => exact .direct hl hr ha he
  | pool hu hv he => exact .single hu hv he
  | join h₁ h₂ _ _ ih ig => exact (ih h₁ (h₂.trans hr)).append (ig h₂ hr)

end StockPath
end VASS.Ordinary.Raw.Terminal
