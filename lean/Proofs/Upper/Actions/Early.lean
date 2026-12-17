import Proofs.Upper.Actions.Execute

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b g₁ g₂ : Row d}
variable {H N O W : ℕ}
variable {s : ℕ} {b' : Row d}
variable {tag : Arc d → Bool} {f : Arc d → List (Arc d)} {Q : ℕ}


theorem funded_all (h : Legal S x w) (hf : ∀ a ∈ w.filter tag, ∀ i ∈ S, Funded f i a) :
    Legal S x (perform tag f w) ∧ Restores S (insertions tag f w) := by
  induction w generalizing x with
  | nil => exact ⟨h,fun _ _ => effect_nil _⟩
  | cons a w ih =>
    obtain ⟨hl,hs⟩ := ih (legal_drop h) (fun b hb => hf b (List.mem_filter.mpr
      ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hb).1,(List.mem_filter.mp hb).2⟩))
    have hg : Restores S (action tag f a) ∧ Legal S x (action tag f a) := by
      unfold action
      split
      next he =>
        have ha := hf a (List.mem_filter.mpr ⟨List.mem_cons_self,he⟩)
        refine ⟨fun i hi => (ha i hi).1,?_⟩
        intro u v e i hi
        have h₁ := (ha i hi).2 u v e i (Finset.mem_singleton_self _)
        have h₂ := (legal_drop h).start i hi
        rw [Pi.neg_apply] at h₁
        rw [Pi.add_apply] at h₂
        omega
      next =>
        refine ⟨fun _ _ => effect_nil _,?_⟩
        intro u v e i hi
        obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp e.symm
        simpa using h.start _ hi
    rw [perform_cons,insertions_cons]
    refine ⟨hg.2.append ((legal_cons h.start hl).increase ?_),hg.1.append hs⟩
    intro i hi
    rw [Pi.add_apply,hg.1 i hi,add_zero]

theorem funded_before (h : Allowed tag f S x (u ++ w) H Q) (hl : Legal S y v)
    (he : ∀ i ∈ S, Before x u i H) (hv : v.filter tag = u.filter tag) :
    Legal S y (perform tag f v) ∧
      ∀ i ∈ S, effect (perform tag f v) i = effect v i := by
  have hf : ∀ a ∈ v.filter tag, ∀ i ∈ S, Funded f i a := by
    rw [hv]
    exact fun a ha i hi => h.local_word hi (he i hi) _ ha
  obtain ⟨hl',hs⟩ := funded_all hl hf
  refine ⟨hl',fun i hi => ?_⟩
  rw [effect_perform,hs i hi,add_zero]

theorem funded_after (h : Allowed tag f S x w H Q) (hi : i ∈ S)
    (he : v.filter tag = w.filter tag)
    (hy : (R : ℤ) + Q + max 0 (b i) + effort v ≤ y i) :
    Legal {i} y (perform tag f v) ∧
      (R : ℤ) + max 0 (b i) ≤ y i + effect (perform tag f v) i := by
  obtain ⟨s,t,rfl,hf,hq⟩ := h.divide hi he
  rw [effort_append] at hy
  have hs : Legal {i} y s := by
    apply Legal.increase (protected_effort (S := {i}) (w := s) le_rfl)
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    omega
  obtain ⟨hl,hz⟩ := funded_all hs (tag := tag) (f := f) (by
    intro a ha j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact hf _ ha)
  have ht : Protected {i} (effort t+Q) (perform tag f t) := by
    apply (legal_merge (protected_effort (w := t) le_rfl) hq).increase
    intro j _
    simp
  have he' := effect_effort s i
  have hs' : effect (perform tag f s) i = effect s i := by
    rw [effect_perform,hz i (Finset.mem_singleton_self _),add_zero]
  rw [perform_append]
  refine ⟨hl.append (Legal.increase ht ?_),?_⟩
  · intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    rw [Pi.add_apply]
    omega
  · have : 0 ≤ (↑(effort t+Q) : ℤ) + effect (perform tag f t) i :=
      Legal.finish ht i (Finset.mem_singleton_self i)
    rw [effect_append]
    omega

end VASS.Ordinary.Travel
