import Proofs.Upper.Axes.Tour

/-! Insert cycles at visited base controls. The resulting object is
an actual closed control walk, with the precise edge count and effect. -/

namespace VASS.Ordinary.Tour

variable {d p : ℕ} {G w : List (Arc d)}

theorem splice (h : Tour G p w) {c : List (Arc d)} (hc : SimpleCycle G c) :
    ∃ r, Tour G p r ∧ r.length = w.length + c.length ∧
      ∀ i, effect r i = effect w i + effect c i := by
  obtain ⟨⟨s,hs⟩,hne,_⟩ := hc
  cases c with
  | nil => contradiction
  | cons a c =>
    have ha := hs.subset List.mem_cons_self
    obtain ⟨u,v,rfl,hu,hv⟩ := h.1.at_source (h.2 ha)
    have e := (Walk.cons_iff.mp hs).1
    subst s
    refine ⟨_,⟨hu.append (hs.append (.cons ha hv)),?_⟩,?_,?_⟩
    · intro b hb
      rcases List.mem_append.mp (h.2 hb) with hu|hv
      · exact List.mem_append_left _ hu
      exact List.mem_append_right _ (List.mem_append_right _ hv)
    · rw [List.length_append,List.length_append,List.length_append]
      omega
    · intro i
      rw [effect_append,effect_append,effect_append]
      omega

theorem insert_all (h : Tour G p w) (cs : List (List (Arc d)))
    (hc : ∀ c ∈ cs, SimpleCycle G c) :
    ∃ r, Tour G p r ∧ r.length = w.length + cs.flatten.length ∧
      ∀ i, effect r i = effect w i + effect cs.flatten i := by
  induction cs with
  | nil => exact ⟨w,h,rfl,by simp⟩
  | cons c cs ih =>
    obtain ⟨r,hr,hl,he⟩ := ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))
    obtain ⟨v,hv,hl',he'⟩ := hr.splice (hc c List.mem_cons_self)
    refine ⟨v,hv,?_,?_⟩
    · rw [hl',hl,List.flatten_cons,List.length_append]
      omega
    · intro i
      rw [he',he,List.flatten_cons,effect_append]
      omega

theorem amplify (h : Tour G p w) (cs : List (List (Arc d)))
    (hc : ∀ c ∈ cs, SimpleCycle G c) (k : ℕ) :
    ∃ r, Tour G p r ∧ r.length = w.length + k*cs.flatten.length ∧
      ∀ i, effect r i = effect w i + k*effect cs.flatten i := by
  induction k with
  | zero => exact ⟨w,h,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨r,hr,hl,he⟩ := ih
    obtain ⟨v,hv,hl',he'⟩ := hr.insert_all cs hc
    refine ⟨v,hv,?_,fun i => ?_⟩
    · rw [hl',hl,Nat.succ_mul,Nat.add_assoc]
    · rw [he',he,Int.natCast_succ,add_mul,one_mul,add_assoc]

end VASS.Ordinary.Tour
