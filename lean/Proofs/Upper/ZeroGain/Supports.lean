import Statements.ZeroGain
import Proofs.Upper.Blocks.Cover
import Proofs.Upper.Return.Relabel

/-! A disconnected restoring inventory may only be used if a single
restoring return covers it. One copy of this return connects every
positive multiple of the inventory. -/

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}

variable {bs : List (List (Arc d))}

def Covered (G : List (Arc d)) (p : ℕ) (C : Finset (Fin d)) (B : ℕ)
    (b : List (Arc d)) :=
  Block G C B b ∧ ∃ q t, SameComponent G p q ∧ Walk G q t q ∧ Restores C t ∧ b ⊆ t

theorem covered_list (G : List (Arc d)) (p : ℕ) (C : Finset (Fin d)) (B : ℕ) :
    ∃ l : List (List (Arc d)), ∀ b, b ∈ l ↔ Covered G p C B b := by
  classical
  refine ⟨(words G B).filter fun b => decide (Covered G p C B b),?_⟩
  intro b
  rw [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨words_mem G b B h.1.sub h.1.length,h⟩⟩

theorem Covered.amplify (h : Covered G p C B w) :
    ∃ a : Row d, ∀ n : ℕ, ∃ v, (Restores C v ∧ ∃ q, SameComponent G p q ∧ Walk G q v q) ∧
      ∀ i, effect v i = a i + n * effect w i := by
  obtain ⟨hb,q,t,hq,ht,hz,hs⟩ := h
  refine ⟨effect t,fun n => ?_⟩
  have hr := restrict_walk ht (List.Subset.refl t)
  obtain ⟨v,hv,he⟩ := euler_circuit t q (t ++ copies w n)
    (rooted hr (List.Subset.refl _))
    (List.append_subset.mpr ⟨List.Subset.refl _,copies_subset hs n⟩)
    (fun _ ha => List.mem_append_left _ ha) (ht.balanced.append (hb.balanced.copies n))
  refine ⟨v,⟨(hz.append (hb.zero.copies n)).perm he.symm,q,hq,hv.mono ht.subset⟩,?_⟩
  intro i
  rw [effect_perm he,effect_append,effect_copies]

theorem amplify_all (h : ∀ b ∈ bs, Covered G p C B b) :
    ∃ a : Row d, ∀ n : ℕ, ∃ cs : List (List (Arc d)),
      (∀ w ∈ cs, Restores C w ∧ ∃ q, SameComponent G p q ∧ Walk G q w q) ∧
      ∀ i, effect cs.flatten i = a i + n * effect bs.flatten i := by
  induction bs with
  | nil => exact ⟨0,fun _ => ⟨[],by simp,by simp⟩⟩
  | cons b bs ih =>
    obtain ⟨a,ha⟩ := (h b List.mem_cons_self).amplify
    obtain ⟨a',ha'⟩ := ih fun _ hb => h _ (List.mem_cons_of_mem _ hb)
    refine ⟨a+a',fun n => ?_⟩
    obtain ⟨w,hw,he⟩ := ha n
    obtain ⟨cs,hs,hf⟩ := ha' n
    refine ⟨w::cs,?_,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro hw hs
    · intro i
      rw [List.flatten_cons,List.flatten_cons,effect_append,effect_append,he,hf,
        Pi.add_apply,mul_add]
      omega

theorem supply_of_gain (h : ∀ b ∈ bs, Covered G p C B b)
    (hg : ∀ i ∈ U, 0 < effect bs.flatten i) : ∃ cs, Supply G p C U cs := by
  obtain ⟨a,ha⟩ := amplify_all h
  let M := Finset.univ.sup fun i => (a i).natAbs
  obtain ⟨cs,hs,he⟩ := ha (M+1)
  refine ⟨cs,hs,fun i hi => ?_⟩
  rw [he]
  have hm : (a i).natAbs ≤ M :=
    Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ i)
  have hz := le_mul_of_one_le_right (Int.natCast_nonneg (M+1))
    (show 1 ≤ effect bs.flatten i from hg _ hi)
  omega

end VASS.Ordinary.Travel
