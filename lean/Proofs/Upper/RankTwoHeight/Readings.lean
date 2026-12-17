import Proofs.Upper.RankTwoHeight.Stage

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}

namespace Heights

variable {f : Price d} {z : Stock d} {X Y Z : Stocking d}
variable {s : ℕ → Config d}

structure Readings (G : List (Arc d)) (W : Finset (Fin d)) (p q : ℕ)
    (x : Row d) (w : List (Arc d)) (s : ℕ → Config d) : Prop where
  pre : ∀ a, Walk G p (w.take a) (s a).pc
  post : ∀ a, Walk G (s a).pc (w.drop a) q
  exact : ∀ a, ∀ i ∈ W, ((s a).stock i : ℤ) = x i + effect (w.take a) i
  zero : ∀ a, ∀ i ∉ W, (s a).stock i = 0

theorem readings (hw : Walk G p w q) (hx : Legal W x w) :
    ∃ s, Readings G W p q x w s := by
  have cuts (a : ℕ) : ∃ r, Walk G p (w.take a) r ∧ Walk G r (w.drop a) q :=
    (show Walk G p (w.take a ++ w.drop a) q by rwa [List.take_append_drop]).cut
  choose pc hp hq using cuts
  refine ⟨fun a => ⟨pc a,fun i => if i ∈ W then (x i + effect (w.take a) i).toNat
    else 0⟩,hp,hq,?_,?_⟩
  · intro a i hi
    simp only [if_pos hi]
    exact Int.toNat_of_nonneg (hx _ _ (List.take_append_drop a w).symm i hi)
  · intro a i hi;exact if_neg hi

theorem unique (h₁ : Walk G p u q) (h₂ : Walk G p u r) : q = r := by
  induction h₁ with
  | nil => cases h₂;rfl
  | cons _ _ ih => exact ih (Walk.cons_iff.mp h₂).2.2

namespace Readings

variable (ht : Readings G W p q x w s)

include ht

theorem number (hl : G.length ≤ L) : (seen s w.length).card ≤ L+1 := by
  let Q := G.map Arc.src ++ [q]
  have hm : seen s w.length ⊆ Q.toFinset := by
    intro c hc
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hc
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp (ht.post a).start with h|h
    · obtain ⟨b,hb,he⟩ := List.mem_map.mp h
      rw [← he]
      exact List.mem_append_left _ (List.mem_map_of_mem ((ht.post a).subset hb))
    · exact List.mem_append_right _ h
  exact (Finset.card_le_card hm).trans ((List.toFinset_card_le Q).trans
    (by simpa [Q] using hl))

theorem initial (h : ∀ i ∈ W, x i ≤ A) : Linear.Bounded A (s 0).stock := by
  intro i
  by_cases hi : i ∈ W
  · have he := ht.exact 0 i hi
    rw [List.take_zero,effect_nil,add_zero] at he
    exact_mod_cast he.trans_le (h i hi)
  rw [ht.zero 0 i hi];omega

theorem step (hv : BoundUpdates G V) (ha : a < w.length) (i : Fin d) :
    (s (a+1)).stock i ≤ (s a).stock i + V := by
  by_cases hi : i ∈ W
  · have he := ht.exact (a+1) i hi
    rw [List.take_succ_eq_append_getElem ha,effect_append,effect_cons,effect_nil,
      add_zero,← add_assoc,← ht.exact a i hi] at he
    have hw := (ht.post 0).subset
    rw [List.drop_zero] at hw
    have h := hv _ (hw (List.getElem_mem ha)) i
    omega
  rw [ht.zero _ _ hi];omega

theorem interval (hab : a ≤ b) (hp : (s a).pc = (s b).pc) :
    ∃ v, w = w.take a ++ v ++ w.drop b ∧ Walk G (s a).pc v (s a).pc ∧
      ∀ i ∈ W, (s b).stock i = ((s a).stock i : ℤ) + effect v i := by
  let v := (w.drop a).take (b-a)
  have h : w.take b = w.take a ++ v :=
    (congrArg (fun k => w.take k) (Nat.add_sub_of_le hab).symm).trans List.take_add
  have h₁ := ht.pre b
  rw [h,← hp] at h₁
  obtain ⟨r,hu,hv⟩ := h₁.cut
  have he := unique hu (ht.pre a)
  refine ⟨v,by rw [← h,List.take_append_drop],he ▸ hv,?_⟩
  intro i hi
  rw [ht.exact b i hi,ht.exact a i hi,h,effect_append,add_assoc]

end Readings
end Heights
end VASS.Ordinary.Raw.Terminal
